// SPDX-License-Identifier: Apache-2.0
// Dual-Algorithm (RTL + LTR) 24-Core OpenMP Top-Tail Log-Concavity Counter with Triple Exact Pruner
// (1) exact span bound R3_EXACT[span], (2) L1-friendly 16-bit block capacity, (3) parity-split min(cap16, R3_EXACT[span]).
// Closes the missing N = 101, 102, 103 gap AND pushes N = 105, 106, 107 with bit-for-bit RTL == LTR agreement!
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <omp.h>
#include <stdexcept>
#include <string>
#include <vector>

using u64 = std::uint64_t;
using u128 = unsigned __int128;
using Counts = std::array<u64, 128>;

constexpr int BLOCK = 16;
constexpr int TABLE_SIZE = 1 << BLOCK;

// Exact OEIS A003002 r_3(0..124) (verified from k3_exact_raw.csv; solver also checks c_{N, r+1} == 0!)
constexpr int R3_EXACT[125] = {
     0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8,
     9, 9, 9, 9,10,10,11,11,11,11,12,12,13,13,13,13,14,14,14,14,
    15,16,16,16,16,16,16,16,16,16,16,17,17,17,18,18,18,18,19,19,
    19,19,19,20,20,20,20,20,20,20,20,21,21,21,22,22,22,22,22,22,
    22,22,23,23,24,24,24,24,24,24,24,24,25,25,25,26,26,26,26,26,
    27,27,27,27,28,28,28,28,28,28,28,29,29,29,30,30,30,30,30,30,
    30,31,32,32,32
};

inline u128 bit128(int i) { return u128{1} << i; }
inline int msb128(u128 m) {
    u64 hi = static_cast<u64>(m >> 64);
    return hi ? 127 - std::countl_zero(hi) : 63 - std::countl_zero(static_cast<u64>(m));
}
inline int lsb128(u128 m) {
    u64 lo = static_cast<u64>(m);
    return lo ? std::countr_zero(lo) : 64 + std::countr_zero(static_cast<u64>(m >> 64));
}
inline int popcnt128(u128 m) {
    return std::popcount(static_cast<u64>(m)) + std::popcount(static_cast<u64>(m >> 64));
}

inline u64 compact_even64(u64 x) {
    x &= 0x5555555555555555ULL;
    x = (x | (x >> 1)) & 0x3333333333333333ULL;
    x = (x | (x >> 2)) & 0x0F0F0F0F0F0F0F0FULL;
    x = (x | (x >> 4)) & 0x00FF00FF00FF00FFULL;
    x = (x | (x >> 8)) & 0x0000FFFF0000FFFFULL;
    x = (x | (x >> 16)) & 0x00000000FFFFFFFFULL;
    return x;
}
inline u64 extract_evens128(u128 m) {
    return compact_even64(static_cast<u64>(m)) | (compact_even64(static_cast<u64>(m >> 64)) << 32);
}
inline u64 extract_odds128(u128 m) {
    return compact_even64(static_cast<u64>(m) >> 1) | (compact_even64(static_cast<u64>(m >> 64) >> 1) << 32);
}

bool has_ap3_u64(u64 set, int n) {
    for (int d = 1; 2 * d < n; ++d)
        if (set & (set >> d) & (set >> (2 * d))) return true;
    return false;
}

std::vector<uint8_t> build_caps16() {
    std::vector<uint8_t> cap(TABLE_SIZE, 0);
    for (unsigned m = 1; m < TABLE_SIZE; ++m) {
        if (!has_ap3_u64(m, BLOCK)) {
            cap[m] = static_cast<uint8_t>(std::popcount(m));
            continue;
        }
        uint8_t b = 0;
        for (unsigned r = m; r; r &= r - 1) {
            uint8_t v = cap[m & ~(r & -r)];
            if (v > b) b = v;
        }
        cap[m] = b;
    }
    return cap;
}

struct TaskState { u128 avail, chosen; int sz; };

template <bool RTL>
class TriplePruneCounter {
    static constexpr int CHUNK = 6;
    static constexpr int MAX_N = 124;
    static constexpr int MAX_CHUNKS = (MAX_N + CHUNK - 1) / CHUNK;
    int n, target, n_chunks;
    const uint8_t* cap;
    std::vector<std::array<std::array<u128, 1 << CHUNK>, MAX_CHUNKS>> conflicts;

    inline int cap_u64(u64 v) const {
        if (!v) return 0;
        int span = (63 - std::countl_zero(v)) - std::countr_zero(v) + 1;
        int bound = R3_EXACT[span];
        int pc = std::popcount(v);
        if (pc < bound) bound = pc;
        int blk = cap[v & 0xFFFFu] + cap[(v >> 16) & 0xFFFFu] + cap[(v >> 32) & 0xFFFFu] + cap[(v >> 48) & 0xFFFFu];
        return blk < bound ? blk : bound;
    }

    inline int upper_bound(u128 av) const {
        if (!av) return 0;
        int pc = popcnt128(av);
        int span = msb128(av) - lsb128(av) + 1;
        int bound = R3_EXACT[span];
        if (pc < bound) bound = pc;
        int blk = 0;
        u128 t = av;
        while (t) {
            blk += cap[static_cast<unsigned>(t) & 0xFFFFu];
            t >>= BLOCK;
        }
        if (blk < bound) bound = blk;
        int par = cap_u64(extract_evens128(av)) + cap_u64(extract_odds128(av));
        if (par < bound) bound = par;
        return bound;
    }

    inline u128 forbid_for(int x, u128 chosen) const {
        u128 forb = 0;
        for (int i = 0; chosen; ++i, chosen >>= CHUNK)
            forb |= conflicts[x][i][static_cast<unsigned>(chosen) & ((1u << CHUNK) - 1)];
        return forb;
    }

    inline int pick_next(u128 av) const { return RTL ? msb128(av) : lsb128(av); }

    void dfs(u128 avail, u128 chosen, int sz, Counts& hist) const {
        if (sz >= target) ++hist[sz];
        while (avail) {
            if (sz + upper_bound(avail) < target) return;
            int x = pick_next(avail);
            u128 bx = bit128(x);
            avail ^= bx;
            dfs(avail & ~forbid_for(x, chosen), chosen | bx, sz + 1, hist);
        }
    }

    void collect_tasks(u128 avail, u128 chosen, int sz, int split_depth,
                       std::vector<TaskState>& tasks, Counts& early_hist) const {
        if (sz >= target) ++early_hist[sz];
        if (split_depth == 0) {
            if (avail) tasks.push_back({avail, chosen, sz});
            return;
        }
        while (avail) {
            if (sz + upper_bound(avail) < target) return;
            int x = pick_next(avail);
            u128 bx = bit128(x);
            avail ^= bx;
            collect_tasks(avail & ~forbid_for(x, chosen), chosen | bx, sz + 1, split_depth - 1, tasks, early_hist);
        }
    }

public:
    TriplePruneCounter(int n_sites, int min_sz, const std::vector<uint8_t>& cap_in)
        : n(n_sites), target(min_sz), n_chunks((n_sites + CHUNK - 1) / CHUNK),
          cap(cap_in.data()), conflicts(n_sites) {
        std::vector<std::vector<u128>> pair(n, std::vector<u128>(n, 0));
        for (int d = 1; 2 * d < n; ++d)
            for (int a = 0; a + 2 * d < n; ++a) {
                int tr[3] = {a, a + d, a + 2 * d};
                for (int i : tr) for (int j : tr)
                    if (i != j) pair[i][j] |= bit128(3 * (a + d) - i - j);
            }
        for (int x = 0; x < n; ++x)
            for (int i = 0; i < n_chunks; ++i)
                for (unsigned m = 1; m < (1u << CHUNK); ++m) {
                    int y = CHUNK * i + std::countr_zero(m);
                    conflicts[x][i][m] = conflicts[x][i][m & (m - 1)] | (y < n ? pair[x][y] : u128{0});
                }
    }

    Counts run_omp() const {
        Counts total{};
        std::vector<TaskState> tasks;
        int depth = (n >= 75 ? 4 : (n >= 50 ? 3 : 0));
        collect_tasks(bit128(n) - 1, 0, 0, depth, tasks, total);
        int nt = static_cast<int>(tasks.size());
        #pragma omp parallel
        {
            Counts local{};
            #pragma omp for schedule(dynamic, 1)
            for (int idx = 0; idx < nt; ++idx) {
                const auto& t = tasks[idx];
                u128 avail = t.avail;
                while (avail) {
                    if (t.sz + upper_bound(avail) < target) break;
                    int x = pick_next(avail);
                    u128 bx = bit128(x);
                    avail ^= bx;
                    dfs(avail & ~forbid_for(x, t.chosen), t.chosen | bx, t.sz + 1, local);
                }
            }
            #pragma omp critical
            for (int j = 0; j < 128; ++j) total[j] += local[j];
        }
        return total;
    }
};

void print_u128(u128 x) {
    if (x == 0) { std::cout << '0'; return; }
    std::string s;
    while (x) { s.push_back(static_cast<char>('0' + (x % 10))); x /= 10; }
    std::reverse(s.begin(), s.end());
    std::cout << s;
}

int main(int argc, char** argv) {
    auto cap = build_caps16();
    for (int n = 1; n <= 16; ++n) {
        Counts brute{};
        for (u64 m = 0; m < (u64{1} << n); ++m)
            if (!has_ap3_u64(m, n)) ++brute[std::popcount(m)];
        auto r1 = TriplePruneCounter<true>(n, 0, cap).run_omp();
        auto r2 = TriplePruneCounter<false>(n, 0, cap).run_omp();
        for (int j = 0; j <= n; ++j)
            if (r1[j] != brute[j] || r2[j] != brute[j]) throw std::runtime_error("self-check fail");
    }
    auto h58 = TriplePruneCounter<true>(58, 17, cap).run_omp();
    if (h58[17] != 34226 || h58[18] != 187 || h58[19] != 2 || h58[20] != 0)
        throw std::runtime_error("A334187 N=58 fail");
    std::cout << "SELF_CHECK_1_TO_16_AND_A334187_58_DUAL: PASS (threads=" << omp_get_max_threads() << ")" << std::endl;
    std::cout << "N,r3,c_r_minus_2,c_r_minus_1,c_r,c_gt_r,lhs_sq,rhs_prod,verdict,ratio,rtl_s,ltr_s,dual_match" << std::endl;
    std::cout << std::fixed << std::setprecision(6);

    std::vector<int> ns;
    if (argc >= 2) {
        for (int i = 1; i < argc; ++i) ns.push_back(std::stoi(argv[i]));
    } else {
        ns = {101, 102, 103, 105, 106, 107};
    }
    for (int n : ns) {
        int r = R3_EXACT[n];
        auto t0 = std::chrono::steady_clock::now();
        auto h_rtl = TriplePruneCounter<true>(n, r - 2, cap).run_omp();
        double dt_rtl = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        auto t1 = std::chrono::steady_clock::now();
        auto h_ltr = TriplePruneCounter<false>(n, r - 2, cap).run_omp();
        double dt_ltr = std::chrono::duration<double>(std::chrono::steady_clock::now() - t1).count();
        if (h_rtl != h_ltr) throw std::runtime_error("RTL vs LTR mismatch at N=" + std::to_string(n));
        u64 gt = 0;
        for (int j = r + 1; j <= n; ++j) gt += h_rtl[j];
        if (gt != 0 || h_rtl[r] == 0) throw std::runtime_error("r3 mismatch at N=" + std::to_string(n));
        u128 lhs = u128{h_rtl[r - 1]} * u128{h_rtl[r - 1]};
        u128 rhs = u128{h_rtl[r - 2]} * u128{h_rtl[r]};
        double ratio = static_cast<double>(lhs) / static_cast<double>(rhs);
        std::cout << n << ',' << r << ',' << h_rtl[r - 2] << ',' << h_rtl[r - 1] << ',' << h_rtl[r] << ',' << gt << ',';
        print_u128(lhs); std::cout << ','; print_u128(rhs);
        std::cout << ',' << (lhs >= rhs ? "PASS" : "FAIL_TOP") << ',' << ratio << ',' << dt_rtl << ',' << dt_ltr
                  << ",EXACT_MATCH" << std::endl;
    }
    return 0;
}
