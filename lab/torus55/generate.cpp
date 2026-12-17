// SPDX-License-Identifier: Apache-2.0
// Regenerate the normalized 18-site census using the shared plane enumerator.
#define main plane_projection_main
#include "../torus7/Projection.cpp"
#undef main
#include <fstream>

int main() {
    setup();
    prepareRows();
    buildNormalized(18);
    std::ofstream out("normal18.bin", std::ios::binary);
    if (!out) return 1;
    for (U mask : normalSets) {
        unsigned char bytes[8];
        for (int i = 0; i < 8; ++i)
            bytes[i] = static_cast<unsigned char>((mask >> (8*i)) & 255u);
        out.write(reinterpret_cast<const char*>(bytes), 8);
    }
    out.close();
    if (!out) return 1;
    std::cout << "wrote " << normalSets.size() << " normalized masks\n";
    return 0;
}
