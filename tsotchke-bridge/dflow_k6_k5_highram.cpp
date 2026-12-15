// High-RAM (cap_pow2 = 1<<27, ~3.2 GiB) Exact D-Flow Potential & Positive-Cycle Closure
// Targets Playbook #32 / ROADMAP #1:
//   - k=6, D=7, 8, 9, 10, 11, 12, 13
//   - k=5, D=25, 26 (W = 100, 104 <= 128)
// Every upper bound is certified by an explicit Bellman-Ford finite potential over all reachable states
// with full post-check over every active edge; every lower bound is certified by an exact periodic
// witness verified against all d in 1..D (plus negative control).
#include <algorithm>
#include <bit>
#include <cstdint>
#include <deque>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using u64 = std::uint64_t;
using u128 = unsigned __int128;

inline u128 bit128(int i) { return u128{1} << i; }

inline u64 mix128(u128 w) {
    u64 lo = static_cast<u64>(w), hi = static_cast<u64>(w >> 64);
    lo ^= hi * 0x9e3779b97f4a7c15ULL;
    lo ^= lo >> 30;
    lo *= 0xbf58476d1ce4e5b9ULL;
    lo ^= lo >> 27;
    return lo ^ (lo >> 31);
}

struct Hash128 {
    std::size_t operator()(u128 w) const noexcept { return static_cast<std::size_t>(mix128(w)); }
};

inline bool permits_k5(int D, u128 prev, int gap) {
    if (gap > D) return true;
    int max_a = D - gap;
    u64 cand = static_cast<u64>(prev) & ((max_a >= 63) ? ~u64{0} : ((u64{1} << (max_a + 1)) - 1));
    while (cand) {
        int a = std::countr_zero(cand);
        if (((prev >> (2 * a + gap)) & 1) &&
            ((prev >> (3 * a + 2 * gap)) & 1) &&
            ((prev >> (4 * a + 3 * gap)) & 1))
            return false;
        cand &= cand - 1;
    }
    return true;
}

inline bool permits_k6(int D, u128 prev, int gap) {
    if (gap > D) return true;
    int max_a = D - gap;
    u64 cand = static_cast<u64>(prev) & ((max_a >= 63) ? ~u64{0} : ((u64{1} << (max_a + 1)) - 1));
    while (cand) {
        int a = std::countr_zero(cand);
        if (((prev >> (2 * a + gap)) & 1) &&
            ((prev >> (3 * a + 2 * gap)) & 1) &&
            ((prev >> (4 * a + 3 * gap)) & 1) &&
            ((prev >> (5 * a + 4 * gap)) & 1))
            return false;
        cand &= cand - 1;
    }
    return true;
}

struct WitnessCheck { bool valid; int ones, period, p, q, first_ap; };

WitnessCheck verify_cyclic_word(int k, int D, const std::string& w) {
    const int P = static_cast<int>(w.size());
    int ones = 0;
    for (char c : w) {
        if (c == '1') ++ones;
        else if (c != '0') throw std::runtime_error("bad char");
    }
    auto has_step = [&](int d) {
        for (int i = 0; i < P; ++i) {
            bool ok = true;
            for (int t = 0; t < k; ++t) {
                if (w[(i + t * d) % P] != '1') { ok = false; break; }
            }
            if (ok) return true;
        }
        return false;
    };
    bool valid = true;
    for (int d = 1; d <= D; ++d) if (has_step(d)) { valid = false; break; }
    int first_ap = P;
    for (int d = 1; d <= P; ++d) if (has_step(d)) { first_ap = d; break; }
    int g = std::gcd(ones, P);
    return {valid, ones, P, ones / g, P / g, first_ap};
}

struct FlatSlot { u128 key; int best; uint32_t pending; };

struct FlatUpperResult {
    bool proved;
    std::size_t states;
    u64 visits;
    int max_surplus;
    u64 verified_edges;
    const char* stop_reason;
};

FlatUpperResult check_upper_flat(int k, int D, int p, int q, std::size_t cap_pow2, u64 visit_limit, int surplus_cap) {
    const int W = (k - 1) * D;
    if (W > 128) throw std::runtime_error("W > 128 unsupported");
    const u128 hist_mask = (W == 128) ? ~u128{0} : (bit128(W) - 1);
    std::vector<FlatSlot> table(cap_pow2, FlatSlot{0, 0, 0});
    const std::size_t mask = cap_pow2 - 1;
    const std::size_t max_states = (cap_pow2 * 7) / 10;

    auto find_slot = [&](u128 key) -> std::size_t {
        std::size_t idx = static_cast<std::size_t>(mix128(key)) & mask;
        while (table[idx].key != 0 && table[idx].key != key) idx = (idx + 1) & mask;
        return idx;
    };

    std::size_t states = 0;
    std::deque<std::size_t> pending;
    {
        std::size_t idx = find_slot(u128{1});
        table[idx] = {u128{1}, q - p, 1};
        states = 1;
        pending.push_back(idx);
    }

    int maximum = q - p;
    u64 visits = 0, verified_edges = 0;
    const char* reason = "PROVED";
    auto permits = [&](u128 st, int g) { return (k == 5) ? permits_k5(D, st, g) : permits_k6(D, st, g); };

    while (!pending.empty()) {
        std::size_t idx = pending.front(); pending.pop_front();
        u128 st = table[idx].key;
        int surplus = table[idx].best;
        table[idx].pending = 0;
        ++visits;

        int max_gap = 1 + (surplus - 1) / p;
        for (int gap = 1; gap <= max_gap; ++gap) {
            if (!permits(st, gap)) continue;
            u128 nx = (gap >= W) ? u128{1} : (((st << gap) | u128{1}) & hist_mask);
            int sc = surplus + q - p * gap;
            std::size_t nidx = find_slot(nx);
            if (table[nidx].key == 0) {
                table[nidx] = {nx, sc, 1};
                ++states;
                if (sc > maximum) maximum = sc;
                pending.push_back(nidx);
            } else if (sc > table[nidx].best) {
                table[nidx].best = sc;
                if (sc > maximum) maximum = sc;
                if (!table[nidx].pending) {
                    table[nidx].pending = 1;
                    pending.push_back(nidx);
                }
            }
        }
        if (states >= max_states) { reason = "MAX_STATES"; break; }
        if (visits >= visit_limit) { reason = "MAX_VISITS"; break; }
        if (maximum >= surplus_cap) { reason = "SURPLUS_CAP"; break; }
    }

    bool ok = (std::string(reason) == "PROVED");
    if (ok) {
        std::size_t init_idx = find_slot(u128{1});
        if (table[init_idx].key != u128{1} || table[init_idx].best < q - p) throw std::runtime_error("init fail");
        for (std::size_t i = 0; i < cap_pow2; ++i) {
            if (table[i].key == 0) continue;
            if (table[i].pending) throw std::runtime_error("unfinished");
            u128 st = table[i].key;
            int surplus = table[i].best;
            int max_gap = 1 + (surplus - 1) / p;
            for (int gap = 1; gap <= max_gap; ++gap) {
                if (!permits(st, gap)) continue;
                u128 nx = (gap >= W) ? u128{1} : (((st << gap) | u128{1}) & hist_mask);
                int sc = surplus + q - p * gap;
                std::size_t nidx = find_slot(nx);
                if (table[nidx].key != nx || table[nidx].best < sc) throw std::runtime_error("potential fail");
                ++verified_edges;
            }
        }
    }
    return {ok, states, visits, maximum, verified_edges, reason};
}

struct BFNode { int best; u128 parent; int gap_from_parent; int relax_cnt; bool pending; };

std::string find_positive_cycle(int k, int D, int p, int q, std::size_t max_states = 4000000, u64 max_visits = 20000000) {
    const int W = (k - 1) * D;
    const u128 hist_mask = (W == 128) ? ~u128{0} : (bit128(W) - 1);
    std::unordered_map<u128, BFNode, Hash128> labels;
    labels.reserve(500000);
    std::deque<u128> pending;
    labels.emplace(u128{1}, BFNode{q - p, 0, 0, 0, true});
    pending.push_back(u128{1});
    u64 visits = 0;
    auto permits = [&](u128 st, int g) { return (k == 5) ? permits_k5(D, st, g) : permits_k6(D, st, g); };

    while (!pending.empty() && labels.size() < max_states && visits < max_visits) {
        u128 st = pending.front(); pending.pop_front();
        auto& cur = labels.at(st);
        int s = cur.best;
        cur.pending = false;
        ++visits;
        int mg = 1 + (s - 1) / p;
        for (int g = 1; g <= mg; ++g) {
            if (!permits(st, g)) continue;
            u128 nx = (g >= W) ? u128{1} : (((st << g) | u128{1}) & hist_mask);
            int sc = s + q - p * g;
            auto [it, ins] = labels.try_emplace(nx, BFNode{sc, st, g, 1, false});
            if (!ins) {
                if (sc <= it->second.best) continue;
                it->second.best = sc;
                it->second.parent = st;
                it->second.gap_from_parent = g;
                it->second.relax_cnt++;
            }
            if (it->second.relax_cnt >= 6 && (it->second.relax_cnt % 4 == 0)) {
                std::unordered_map<u128, int, Hash128> seen;
                std::vector<int> gaps;
                u128 w = nx;
                for (int step = 0; step < 600 && w != 0; ++step) {
                    auto f = seen.find(w);
                    if (f != seen.end()) {
                        std::vector<int> cyc_gaps(gaps.begin() + f->second, gaps.end());
                        std::reverse(cyc_gaps.begin(), cyc_gaps.end());
                        std::string word;
                        for (int gp : cyc_gaps) {
                            for (int z = 0; z < gp - 1; ++z) word.push_back('0');
                            word.push_back('1');
                        }
                        auto chk = verify_cyclic_word(k, D, word);
                        if (chk.valid && chk.ones * q > p * chk.period) return word;
                        break;
                    }
                    seen[w] = static_cast<int>(gaps.size());
                    auto nit = labels.find(w);
                    if (nit == labels.end() || nit->second.parent == 0) break;
                    gaps.push_back(nit->second.gap_from_parent);
                    w = nit->second.parent;
                }
            }
            if (!it->second.pending) { pending.push_back(nx); it->second.pending = true; }
        }
    }
    return "";
}

int main() {
    std::cout << std::fixed << std::setprecision(6);
    if (verify_cyclic_word(6, 5, "10").valid) throw std::runtime_error("neg control fail");
    std::cout << "NEG_CONTROL: PASS\n" << std::flush;

    // 1. Test k=6, D=7, 8, 9, 10, 11, 12
    struct Job { int k, D, p, q; int cap_bits; u64 vlim; };
    std::vector<Job> jobs = {
        {6, 7, 2, 3, 27, 200000000ULL},
        {6, 7, 17, 25, 26, 120000000ULL},
        {6, 8, 2, 3, 27, 200000000ULL},
        {6, 9, 2, 3, 27, 200000000ULL},
        {6, 9, 17, 25, 26, 120000000ULL},
        {6, 10, 2, 3, 26, 150000000ULL},
        {6, 10, 17, 26, 27, 200000000ULL},
        {6, 11, 15, 23, 27, 200000000ULL},
        {6, 11, 13, 20, 27, 200000000ULL},
        {6, 12, 13, 20, 27, 200000000ULL},
        {5, 25, 3, 5, 27, 250000000ULL},
        {5, 26, 3, 5, 27, 250000000ULL},
    };
    for (const auto& j : jobs) {
        auto r = check_upper_flat(j.k, j.D, j.p, j.q, 1ULL << j.cap_bits, j.vlim, 20000);
        std::cout << "UPPER k=" << j.k << " D=" << j.D << " frac=" << j.p << "/" << j.q
                  << " (" << (double(j.p) / j.q) << ") => " << r.stop_reason
                  << " states=" << r.states << " visits=" << r.visits
                  << " max_surplus=" << r.max_surplus << " verified_edges=" << r.verified_edges << "\n"
                  << std::flush;
        if (!r.proved && std::string(r.stop_reason) == "SURPLUS_CAP") {
            std::string w = find_positive_cycle(j.k, j.D, j.p, j.q);
            if (!w.empty()) {
                auto chk = verify_cyclic_word(j.k, j.D, w);
                std::cout << "  FOUND_WITNESS k=" << j.k << " D=" << j.D
                          << " beats " << j.p << "/" << j.q << " => "
                          << chk.p << "/" << chk.q << " (" << chk.ones << "/" << chk.period << "="
                          << (double(chk.ones) / chk.period) << ") first_ap=" << chk.first_ap
                          << " word=" << w << "\n" << std::flush;
            }
        }
    }
    return 0;
}
