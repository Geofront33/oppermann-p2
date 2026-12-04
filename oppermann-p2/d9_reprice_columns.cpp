#include "dyadic_deficit_model.hpp"
#include <iostream>
#include <sstream>
#include <string>

// Propose levels, densities, and D5–D7 axis choices. Lean checks the
// densities and prices against its existing wide Rosser replay.
int main(int argc, char **argv) {
    const int radius = argc > 1 ? std::stoi(argv[1]) : 0;
    const int maxLevel = argc > 2 ? std::stoi(argv[2]) : 832;
    const bool allMarkers = argc == 4 && std::string(argv[3]) == "--all-markers";
    const int levelCap = allMarkers ? 1000 : 832;
    require(0 <= radius && radius <= 820 && 8 < maxLevel && maxLevel <= levelCap);
    int a, z, y, penalty, focus;
    require(bool(std::cin >> a >> z >> y >> penalty >> focus));
    require(a >= 1948 && a < 2210 && penalty == 22 && focus == 16);
    require(allMarkers ? 190 <= z && z <= 215 && z < y : z == 190);
    const Grid grid;
    const prime_axis_rectangle::Bounds trunc(grid, 1200);
    dyadic_adaptive::DeficitSupportModel model(levelCap + 1, penalty, focus);
    model.extend(z);
    const int lastMarker = allMarkers ? (y - 1) / 4 + 1 : 218;
    for (int i = z / 4; i < lastMarker; ++i) {
        int initial;
        require(bool(std::cin >> initial) && 8 < initial && initial <= maxLevel);
        for (int offset = -(radius / 4) * 4; offset <= radius; offset += 4) {
            const int level = initial + offset;
            if (level <= 8 || level > maxLevel) continue;
            const int end = (level + 3) / 4;
            const int oneWordEnd = std::min(223, (a / 4 - 45) / 2 + 1);
            const int early = std::min(end, std::max(0, oneWordEnd - i));
            std::ostringstream candidate;
            bool valid = true;
            for (int r = early; r < end; ++r) {
                const int slack = end - r;
                i64 rho = up(i128(unit) * squarefree_ppm(r), 1000000);
                if (slack <= model.depth) {
                    rho = std::min<i64>(rho, model.AdaptiveModel::density(1, level, slack));
                }
                if (slack == 2 || (slack == 3 && level < 509)) {
                    rho = std::min<i64>(rho, model.fullDeficitDensity(1, level, slack));
                }
                try {
                    const auto mode = mark_rectangle(grid, trunc, a, i, r, rho);
                    candidate << "cell\t" << i << '\t' << r << '\t' << rho << '\t'
                              << mode.method << '\t' << mode.length << '\n';
                } catch (const std::logic_error &failure) {
                    if (!allMarkers || std::string(failure.what()) != "missing rectangle method") throw;
                    valid = false;
                    break;
                }
            }
            if (!valid) continue;
            std::cout << candidate.str();
            std::cout << "column\t" << i << '\t' << level << '\t' << end << '\t'
                      << early << '\t' << model.error(1, level) << '\n';
        }
    }
    int extra;
    require(!(std::cin >> extra));
}
