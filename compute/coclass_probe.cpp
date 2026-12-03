#include <algorithm>
#include <array>
#include <iostream>
#include <random>
#include <set>
#include <string>
#include <vector>

using Matrix = std::array<int, 10>;
const std::array<std::array<int, 2>, 10> positions = {{{0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4}}};
const int index_of[5][5] = {{-1,0,1,2,3},{-1,-1,4,5,6},{-1,-1,-1,7,8},{-1,-1,-1,-1,9},{-1,-1,-1,-1,-1}};
constexpr int field = 3, universe = 59049;
std::array<Matrix, universe> decoded;

int product(int x, int y) {
    const auto& a = decoded[x];
    const auto& b = decoded[y];
    int answer = 0;
    for (int entry = 9; entry >= 0; --entry) {
        const auto [i, j] = positions[entry];
        int value = a[entry] + b[entry];
        for (int k = i + 1; k < j; ++k) {
            value += a[index_of[i][k]] * b[index_of[k][j]];
        }
        answer = field * answer + value % field;
    }
    return answer;
}

int cube(int x) { return product(product(x, x), x); }
int inverse(int x) { return product(product(x, x), product(cube(x), cube(x))); }
int commutator(int x, int y) { return product(inverse(product(y, x)), product(x, y)); }

struct Subgroup {
    std::vector<bool> contains = std::vector<bool>(universe);
    std::vector<int> points{0};
    std::vector<int> generators;

    Subgroup() { contains[0] = true; }

    void include(int x) {
        if (!contains[x]) {
            contains[x] = true;
            points.push_back(x);
        }
    }

    bool add(int generator, int cap = universe) {
        if (contains[generator]) return true;
        generators.push_back(generator);
        const size_t previous = points.size();
        for (size_t i = 0; i < points.size(); ++i) {
            include(product(points[i], generator));
            if (i >= previous) {
                for (int g : generators) include(product(points[i], g));
            }
            if (points.size() > static_cast<size_t>(cap)) return false;
        }
        return true;
    }

    void normalize_by(const std::vector<int>& outer) {
        for (size_t i = 0; i < generators.size(); ++i) {
            for (int g : outer) add(product(product(inverse(g), generators[i]), g));
        }
    }
};

Subgroup commutator_with_group(const Subgroup& inner, const Subgroup& outer) {
    Subgroup result;
    for (int x : inner.generators) {
        for (int y : outer.generators) result.add(commutator(x, y));
    }
    result.normalize_by(outer.generators);
    return result;
}

bool centralizes(int x, const std::vector<int>& generators) {
    return std::all_of(generators.begin(), generators.end(), [x](int y) {
        return product(x, y) == product(y, x);
    });
}

Subgroup upper_step(const Subgroup& group, const Subgroup& previous) {
    Subgroup next;
    for (int x : group.points) {
        if (std::all_of(group.generators.begin(), group.generators.end(), [&previous,x](int y) {
                return previous.contains[commutator(x, y)];
            })) next.add(x);
    }
    return next;
}

int main(int argc, char** argv) {
    const bool sparse = argc > 1 && std::string(argv[1]) == "sparse";
    int tries = argc > 1 && !sparse ? std::stoi(argv[1]) : 6000;
    for (int x = 0; x < universe; ++x) {
        int remaining = x;
        for (int& value : decoded[x]) {
            value = remaining % field;
            remaining /= field;
        }
    }
    for (int x = 0; x < universe; ++x) {
        if (product(x, inverse(x)) != 0) return 2;
    }
    std::mt19937 random(165301);
    std::uniform_int_distribution<int> uniform(1, universe - 1);
    std::vector<std::pair<int, int>> sparse_pairs;
    if (sparse) {
        std::vector<int> sparse_elements;
        for (int x = 1; x < universe; ++x) {
            if (std::count(decoded[x].begin(), decoded[x].end(), 0) >= 8) sparse_elements.push_back(x);
        }
        for (size_t i = 0; i < sparse_elements.size(); ++i) {
            for (size_t j = i + 1; j < sparse_elements.size(); ++j) {
                sparse_pairs.emplace_back(sparse_elements[i], sparse_elements[j]);
            }
        }
        tries = static_cast<int>(sparse_pairs.size());
    }
    std::set<std::vector<int>> seen;
    std::array<int, 7> passed{};
    for (int trial = 0; trial < tries; ++trial) {
        const auto [a, b] = sparse ? sparse_pairs[trial] : std::make_pair(uniform(random), uniform(random));
        Subgroup group;
        group.add(a);
        if (!group.add(b, 729)) continue;
        int order = group.points.size();
        if (order != 243 && order != 729) continue;
        std::vector<int> canonical = group.points;
        std::sort(canonical.begin(), canonical.end());
        if (!seen.insert(canonical).second) continue;
        ++passed[0];
        auto derived = commutator_with_group(group, group);
        auto third = commutator_with_group(derived, group);
        auto fourth = commutator_with_group(third, group);
        if (third.points.size() == 1 || (order == 243) != (fourth.points.size() == 1)) continue;
        ++passed[1];
        Subgroup powers;
        for (int x : group.points) powers.add(cube(x));
        Subgroup frattini = derived;
        for (int x : powers.generators) frattini.add(x);
        if (order != 9 * static_cast<int>(frattini.points.size())) return 3;
        if (std::all_of(derived.generators.begin(), derived.generators.end(),
                        [&powers](int x) { return powers.contains[x]; })) continue;
        ++passed[2];
        Subgroup center_f;
        for (int x : frattini.points) if (centralizes(x, frattini.generators)) center_f.add(x);
        bool centralizer_ok = true;
        for (int x : group.points) {
            if (centralizes(x, center_f.generators) != frattini.contains[x]) centralizer_ok = false;
        }
        if (!centralizer_ok) continue;
        ++passed[3];
        Subgroup center = upper_step(group, Subgroup{});
        Subgroup z2 = upper_step(group, center);
        if (z2.points.size() != 9 * center.points.size() ||
            std::any_of(z2.points.begin(), z2.points.end(), [&center](int x) { return !center.contains[cube(x)]; })) continue;
        ++passed[4];
        // Every derived element starts on superdiagonal two, so its cube vanishes in UT(5,3).
        std::array<int, 2> hall_witness{0, 0};
        for (int x : group.points) {
            for (int y : group.points) {
                if (product(cube(x), cube(y)) != cube(product(x, y))) {
                    hall_witness = {x, y};
                    break;
                }
            }
            if (hall_witness[0]) break;
        }
        if (!hall_witness[0]) continue;
        ++passed[5];
        for (int x : z2.points) {
            if (cube(x) == 0 && !third.contains[x]) {
                std::cout << "WITNESS " << order << ' ' << a << ' ' << b << ' ' << x << ' '
                          << hall_witness[0] << ' ' << hall_witness[1] << '\n';
                ++passed[6];
                break;
            }
        }
        const auto terminal = order == 243 ? z2 : upper_step(group, z2);
        if (terminal.contains != frattini.contains) {
            std::cout << "FRATTINI WITNESS " << order << ' ' << a << ' ' << b << '\n';
        }
    }
    std::cout << "tries " << tries << " filters order/class/nonpowerful/centralizer/quotient/nonregular/witness";
    for (int count : passed) std::cout << ' ' << count;
    std::cout << '\n';
}
