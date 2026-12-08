#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using Pair = std::pair<int, int>;
using Assignment = std::pair<uint64_t, uint64_t>;
constexpr int order = 13;
constexpr int target = 7;
constexpr int types = 456;

std::vector<Pair> pairs(int size) {
    std::vector<Pair> edges;
    for (int u = 0; u < size; ++u) {
        for (int v = u + 1; v < size; ++v) edges.emplace_back(u, v);
    }
    return edges;
}

std::vector<int> catalog(const std::vector<Pair>& edges) {
    std::array<std::array<int, target>, target> index{};
    for (unsigned i = 0; i < edges.size(); ++i) {
        auto [u, v] = edges[i];
        index[u][v] = index[v][u] = i;
    }
    std::vector<int> identity(1 << edges.size(), -1);
    int name = 0;
    for (unsigned code = 0; code < identity.size(); ++code) {
        if (identity[code] >= 0) continue;
        std::array<int, target> permutation{};
        std::iota(permutation.begin(), permutation.end(), 0);
        do {
            unsigned image = 0;
            for (unsigned i = 0; i < edges.size(); ++i) {
                auto [u, v] = edges[i];
                int a = permutation[u], b = permutation[v];
                unsigned bit = (code >> index[a][b]) & 1U;
                image |= (bit ^ (a > b)) << i;
            }
            if (identity[image] >= 0 && identity[image] != name) {
                throw std::logic_error("catalog labels conflict");
            }
            identity[image] = name;
        } while (std::next_permutation(permutation.begin(), permutation.end()));
        ++name;
    }
    if (name != types) throw std::logic_error("wrong number of classes");
    return identity;
}

std::array<bool, types> module_counts(const std::vector<int>& identity, const std::vector<Pair>& edges) {
    std::array<bool, types> processed{};
    std::array<bool, types> needed{};
    int without_pair = 0, without_cycle = 0, without_both = 0;
    int indecomposable = 0;
    const unsigned full = (1U << target) - 1;
    for (unsigned code = 0; code < identity.size(); ++code) {
        int name = identity[code];
        if (processed[name]) continue;
        processed[name] = true;
        std::array<unsigned, target> out{};
        for (unsigned i = 0; i < edges.size(); ++i) {
            auto [u, v] = edges[i];
            if ((code >> i) & 1U) out[u] |= 1U << v;
            else out[v] |= 1U << u;
        }
        bool pair = false, cycle = false, any = false;
        for (unsigned module = 1; module < full; ++module) {
            if (std::popcount(module) < 2) continue;
            unsigned outside = full ^ module;
            unsigned first = out[std::countr_zero(module)] & outside;
            bool uniform = true;
            bool directed_cycle = true;
            for (int v = 0; v < target; ++v) {
                if (!((module >> v) & 1U)) continue;
                if ((out[v] & outside) != first) uniform = false;
                if (std::popcount(out[v] & module) != 1) directed_cycle = false;
            }
            if (!uniform) continue;
            any = true;
            if (std::popcount(module) == 2) pair = true;
            if (std::popcount(module) == 3 && directed_cycle) cycle = true;
        }
        without_pair += !pair;
        without_cycle += !cycle;
        without_both += !pair && !cycle;
        needed[name] = !pair && !cycle;
        indecomposable += !any;
    }
    std::cout << "types_without_pair_module=" << without_pair
              << " types_without_C3_module=" << without_cycle
              << " types_without_either=" << without_both
              << " indecomposable_types=" << indecomposable << '\n';
    return needed;
}

using HostMap = std::array<std::array<int, order>, order>;

struct Embedding {
    std::array<int, 21> shifts;
    unsigned reversals = 0;

    unsigned projection(uint64_t host) const {
        unsigned code = 0;
        for (unsigned i = 0; i < shifts.size(); ++i) {
            code |= static_cast<unsigned>((host >> shifts[i]) & 1ULL) << i;
        }
        return code ^ reversals;
    }
};

struct HostOrbits {
    std::array<int, order> cycle;
    HostMap signed_index{};
    int variables = 0;

    explicit HostOrbits(int moved_orbits) {
        for (int u = 0; u < order; ++u) {
            cycle[u] = (u < 3 * moved_orbits) ? u - u % 3 + (u + 1) % 3 : u;
        }
        for (auto [u, v] : pairs(order)) {
            if (signed_index[u][v]) continue;
            ++variables;
            for (int j = 0; j < 3; ++j) {
                signed_index[u][v] = variables;
                signed_index[v][u] = -variables;
                u = cycle[u];
                v = cycle[v];
            }
        }
    }

    std::vector<Embedding> projections(const std::vector<Pair>& edges) const {
        std::vector<Embedding> result;
        for (unsigned subset = 1; subset < (1U << order); ++subset) {
            if (std::popcount(subset) != target) continue;
            unsigned image = subset;
            bool least = true;
            for (int j = 0; j < 2; ++j) {
                unsigned next = 0;
                for (int u = 0; u < order; ++u) next |= ((image >> u) & 1U) << cycle[u];
                image = next;
                if (image < subset) least = false;
            }
            if (!least) continue;
            std::vector<int> vertices;
            for (int u = 0; u < order; ++u) if ((subset >> u) & 1U) vertices.push_back(u);
            Embedding embedding;
            for (unsigned i = 0; i < edges.size(); ++i) {
                auto [u, v] = edges[i];
                int signed_bit = signed_index[vertices[u]][vertices[v]];
                embedding.shifts[i] = std::abs(signed_bit) - 1;
                if (signed_bit < 0) embedding.reversals |= 1U << i;
            }
            result.push_back(embedding);
        }
        return result;
    }
};

std::set<Assignment> transitive_constraints(const HostOrbits& host, int moved_orbits,
                                           const std::vector<int>& occupancy, int fixed) {
    std::vector<int> selected;
    for (int i = 0; i < moved_orbits; ++i) {
        for (int j = 0; j < occupancy[i]; ++j) selected.push_back(3 * i + j);
    }
    for (int i = 0; i < fixed; ++i) selected.push_back(3 * moved_orbits + i);
    std::set<Assignment> result;
    do {
        int last_fixed = -1;
        bool consistent = true;
        for (int v : selected) {
            if (v < 3 * moved_orbits) continue;
            if (v < last_fixed) consistent = false;
            last_fixed = v;
        }
        if (!consistent) continue;
        uint64_t mask = 0, bits = 0;
        for (auto [u, v] : pairs(target)) {
            int signed_bit = host.signed_index[selected[u]][selected[v]];
            uint64_t bit = 1ULL << (std::abs(signed_bit) - 1);
            if ((mask & bit) && ((bits & bit) != 0) != (signed_bit > 0)) consistent = false;
            mask |= bit;
            if (signed_bit > 0) bits |= bit;
        }
        if (consistent) result.insert({mask, bits});
    } while (std::next_permutation(selected.begin(), selected.end()));
    return result;
}

unsigned cyclic_code(const std::vector<Pair>& edges, unsigned differences) {
    unsigned code = 0;
    for (unsigned i = 0; i < edges.size(); ++i) {
        auto [u, v] = edges[i];
        if ((differences >> (v - u)) & 1U) code |= 1U << i;
    }
    return code;
}

std::set<Assignment> pattern_constraints(const std::vector<Embedding>& embeddings,
                                         const std::vector<int>& identity,
                                         unsigned target_code, unsigned expected_labels) {
    std::vector<unsigned> labels;
    for (unsigned code = 0; code < identity.size(); ++code) {
        if (identity[code] == identity[target_code]) labels.push_back(code);
    }
    if (labels.size() != expected_labels) throw std::logic_error("wrong number of pattern labels");
    std::set<Assignment> result;
    for (const auto& embedding : embeddings) {
        for (unsigned code : labels) {
            unsigned required = code ^ embedding.reversals;
            uint64_t mask = 0, bits = 0;
            bool consistent = true;
            for (unsigned i = 0; i < embedding.shifts.size(); ++i) {
                uint64_t bit = 1ULL << embedding.shifts[i];
                bool forward = (required >> i) & 1U;
                if ((mask & bit) && ((bits & bit) != 0) != forward) {
                    consistent = false;
                    break;
                }
                mask |= bit;
                if (forward) bits |= bit;
            }
            if (consistent) result.insert({mask, bits});
        }
    }
    return result;
}

using CubeGroups = std::vector<std::pair<uint64_t, std::vector<uint64_t>>>;

CubeGroups group_by_mask(const std::set<Assignment>& assignments) {
    CubeGroups groups;
    for (auto [mask, bits] : assignments) {
        if (groups.empty() || groups.back().first != mask) groups.emplace_back(mask, std::vector<uint64_t>{});
        groups.back().second.push_back(bits);
    }
    return groups;
}

std::set<Assignment> intersect_constraints(const std::set<Assignment>& left,
                                           const std::set<Assignment>& right,
                                           std::chrono::steady_clock::time_point deadline) {
    auto left_groups = group_by_mask(left);
    auto right_groups = group_by_mask(right);
    std::set<Assignment> joint;
    for (const auto& [lm, left_bits] : left_groups) {
        if (std::chrono::steady_clock::now() >= deadline) throw std::runtime_error("constraint intersection timed out");
        for (const auto& [rm, right_bits] : right_groups) {
            uint64_t common = lm & rm;
            if (left_bits.size() * right_bits.size() < 512) {
                for (uint64_t lb : left_bits) {
                    for (uint64_t rb : right_bits) {
                        if (((lb ^ rb) & common) == 0) joint.insert({lm | rm, lb | rb});
                    }
                }
                continue;
            }
            std::unordered_multimap<uint64_t, uint64_t> index;
            index.reserve(right_bits.size());
            for (uint64_t rb : right_bits) index.emplace(rb & common, rb);
            for (uint64_t lb : left_bits) {
                auto [first, last] = index.equal_range(lb & common);
                for (auto it = first; it != last; ++it) joint.insert({lm | rm, lb | it->second});
            }
        }
    }
    return joint;
}

void print_host(const HostOrbits& host, uint64_t assignment) {
    for (int u = 0; u < order; ++u) {
        for (int v = 0; v < order; ++v) {
            int index = host.signed_index[u][v];
            if (u == v) std::cout << '0';
            else std::cout << (((assignment >> (std::abs(index) - 1)) & 1ULL) ^ (index < 0));
        }
        std::cout << '\n';
    }
}

using PartialMatch = std::array<int, target>;
constexpr unsigned paley_differences = 22;
constexpr unsigned carousel_differences = 14;

bool cyclic_arc(int u, int v, unsigned differences) {
    return (differences >> ((v + target - u) % target)) & 1U;
}

bool least_match(const PartialMatch& match) {
    for (int r = 0; r < target; ++r) {
        for (int p = 0; p < target; ++p) {
            for (int square : {1, 2, 4}) {
                PartialMatch other;
                other.fill(-1);
                for (int u = 0; u < target; ++u) {
                    if (match[u] >= 0) other[(u + r) % target] = (square * match[u] + p) % target;
                }
                if (other < match) return false;
            }
        }
    }
    return true;
}

std::vector<PartialMatch> amalgams(int overlap) {
    std::vector<PartialMatch> result;
    for (unsigned left = 1; left < (1U << target); ++left) {
        if (std::popcount(left) != overlap) continue;
        for (unsigned right = 1; right < (1U << target); ++right) {
            if (std::popcount(right) != overlap) continue;
            std::vector<int> permutation;
            for (int v = 0; v < target; ++v) if ((right >> v) & 1U) permutation.push_back(v);
            do {
                PartialMatch match;
                match.fill(-1);
                int index = 0;
                for (int v = 0; v < target; ++v) if ((left >> v) & 1U) match[v] = permutation[index++];
                bool compatible = true;
                for (auto [u, v] : pairs(target)) {
                    if (match[u] < 0 || match[v] < 0) continue;
                    if (cyclic_arc(u, v, carousel_differences) != cyclic_arc(match[u], match[v], paley_differences)) {
                        compatible = false;
                        break;
                    }
                }
                if (compatible && least_match(match)) result.push_back(match);
            } while (std::next_permutation(permutation.begin(), permutation.end()));
        }
    }
    return result;
}

struct QuotientProjection {
    unsigned fixed_code = 0;
    std::vector<Pair> copy_bits;

    unsigned projection(unsigned assignment) const {
        unsigned code = fixed_code;
        for (auto [source, dest] : copy_bits) code |= ((assignment >> source) & 1U) << dest;
        return code;
    }
};

int quotient(const std::vector<int>& identity, const std::vector<Pair>& edges,
             std::chrono::steady_clock::time_point deadline) {
    const int quotient_order = 11;
    const int no_arc = 0;
    auto needed = module_counts(identity, edges);
    if (!needed[identity[cyclic_code(edges, paley_differences)]] ||
        !needed[identity[cyclic_code(edges, carousel_differences)]]) {
        throw std::logic_error("both amalgam anchors must be required in the quotient");
    }
    auto demand = std::count(needed.begin(), needed.end(), true);
    int best = 0;
    uint64_t tested = 0;
    for (int overlap = 3; overlap <= target; ++overlap) {
        auto branches = amalgams(overlap);
        std::cout << "overlap=" << overlap << " amalgams=" << branches.size() << '\n';
        for (auto branch : branches) {
            HostMap direction{};
            for (auto [u, v] : edges) {
                direction[u][v] = cyclic_arc(u, v, paley_differences) ? 1 : -1;
                direction[v][u] = -direction[u][v];
            }
            int next = 7;
            for (int& v : branch) if (v < 0) v = next++;
            for (auto [x, y] : edges) {
                int u = branch[x], v = branch[y];
                direction[u][v] = cyclic_arc(x, y, carousel_differences) ? 1 : -1;
                direction[v][u] = -direction[u][v];
            }
            HostMap variables{};
            int free = 0;
            for (auto [u, v] : pairs(quotient_order)) if (direction[u][v] == no_arc) variables[u][v] = free++;
            std::vector<QuotientProjection> all;
            for (unsigned subset = 1; subset < (1U << quotient_order); ++subset) {
                if (std::popcount(subset) != target) continue;
                std::vector<int> vertices;
                for (int u = 0; u < quotient_order; ++u) if ((subset >> u) & 1U) vertices.push_back(u);
                QuotientProjection projection;
                for (unsigned i = 0; i < edges.size(); ++i) {
                    auto [x, y] = edges[i];
                    int u = vertices[x], v = vertices[y];
                    if (direction[u][v] == 0) projection.copy_bits.emplace_back(variables[u][v], i);
                    if (direction[u][v] > 0) projection.fixed_code |= 1U << i;
                }
                all.push_back(std::move(projection));
            }
            int branch_best = 0;
            for (unsigned assignment = 0; assignment < (1U << free); ++assignment) {
                if ((tested & 1023ULL) == 0 && std::chrono::steady_clock::now() >= deadline) {
                    std::cout << "OPEN checked=" << tested << " best=" << best << '\n';
                    return 3;
                }
                std::array<bool, types> observed{};
                int count = 0;
                for (const auto& projection : all) {
                    int name = identity[projection.projection(assignment)];
                    if (needed[name] && !observed[name]) {
                        observed[name] = true;
                        ++count;
                    }
                }
                ++tested;
                best = std::max(best, count);
                branch_best = std::max(branch_best, count);
                if (count == demand) {
                    std::cout << "QUOTIENT_FOUND checked=" << tested << " demand=" << demand << '\n';
                    for (int u = 0; u < quotient_order; ++u) {
                        for (int v = 0; v < quotient_order; ++v) {
                            if (u == v) std::cout << '0';
                            else if (direction[u][v] != no_arc) std::cout << (direction[u][v] > 0);
                            else if (u < v) std::cout << ((assignment >> variables[u][v]) & 1U);
                            else std::cout << (1U ^ ((assignment >> variables[v][u]) & 1U));
                        }
                        std::cout << '\n';
                    }
                    return 0;
                }
            }
            std::cout << "branch_free=" << free << " branch_best=" << branch_best << '\n';
        }
    }
    std::cout << "CLOSED checked=" << tested << " best=" << best << " demand=" << demand << '\n';
    return 0;
}

int main(int argc, char** argv) {
    int moved_orbits = argc > 1 ? std::atoi(argv[1]) : 4;
    int seconds = argc > 2 ? std::atoi(argv[2]) : 60;
    std::string method = argc > 3 ? argv[3] : "transitive";
    if (method != "transitive" && method != "paley" && method != "carousel" && method != "quotient") return 2;
    if (moved_orbits < 1 || moved_orbits > 4 || seconds <= 0) return 2;
    auto deadline = std::chrono::steady_clock::now() + std::chrono::seconds(seconds);
    auto edges = pairs(target);
    auto identity = catalog(edges);
    if (method == "quotient") return quotient(identity, edges, deadline);
    if (argc > 4 && std::string(argv[4]) == "module") {
        module_counts(identity, edges);
        return 0;
    }
    HostOrbits host(moved_orbits);
    auto embeddings = host.projections(edges);
    std::uint64_t all = (1ULL << host.variables) - 1;
    std::cout << "variables=" << host.variables << " subset_orbits=" << embeddings.size() << '\n';
    std::set<Assignment> cubes;
    for (int double_count = 0; double_count <= moved_orbits; ++double_count) {
        for (int single_count = 0; double_count + single_count <= moved_orbits; ++single_count) {
            int fixed = target - 2 * double_count - single_count;
            if (fixed < 0 || fixed > order - 3 * moved_orbits) continue;
            std::vector<int> occupancy(moved_orbits);
            std::fill_n(occupancy.begin(), double_count, 2);
            std::fill_n(occupancy.begin() + double_count, single_count, 1);
            auto branch = transitive_constraints(host, moved_orbits, occupancy, fixed);
            std::cout << "twos=" << double_count << " ones=" << single_count << " fixed=" << fixed;
            std::cout << " cubes=" << branch.size();
            if (!branch.empty()) std::cout << " free=" << host.variables - std::popcount(branch.begin()->first);
            std::cout << '\n';
            cubes.insert(branch.begin(), branch.end());
        }
    }
    if (method != "transitive") {
        auto paley = pattern_constraints(embeddings, identity, cyclic_code(edges, paley_differences), 240);
        std::cout << "TT7_cubes=" << cubes.size() << " Paley_cubes=" << paley.size() << '\n';
        try {
            cubes = intersect_constraints(cubes, paley, deadline);
            std::cout << "joint_cubes=" << cubes.size() << '\n';
            if (method == "carousel") {
                auto carousel = pattern_constraints(embeddings, identity, cyclic_code(edges, carousel_differences), 720);
                std::cout << "carousel_cubes=" << carousel.size() << '\n';
                cubes = intersect_constraints(cubes, carousel, deadline);
                std::cout << "triple_cubes=" << cubes.size() << '\n';
            }
        } catch (const std::runtime_error& error) {
            std::cout << "OPEN " << error.what() << '\n';
            return 3;
        }
    }

    uint64_t expected_attempts = 0;
    for (auto [mask, bits] : cubes) expected_attempts += 1ULL << (host.variables - std::popcount(mask));
    std::cout << "expected_attempts=" << expected_attempts << '\n';
    if (argc > 4 && std::string(argv[4]) == "plan") return 0;

    int best = 0;
    uint64_t attempts = 0;
    uint64_t tested = 0;
    auto check = [&](uint64_t assignment) {
        std::array<bool, types> observed{};
        int count = 0;
        for (const auto& embedding : embeddings) {
            int name = identity[embedding.projection(assignment)];
            if (!observed[name]) {
                observed[name] = true;
                ++count;
            }
        }
        if (count > best) best = count;
        return count == types;
    };

    std::unordered_set<uint64_t> seen;
    for (auto [mask, bits] : cubes) {
        std::uint64_t free = all ^ mask;
        for (std::uint64_t extra = free;; extra = (extra - 1) & free) {
            ++attempts;
            if ((attempts & 1023ULL) == 1 && std::chrono::steady_clock::now() >= deadline) {
                std::cout << "OPEN attempted=" << attempts - 1 << " checked=" << tested << " best=" << best << '\n';
                return 3;
            }
            if (seen.insert(bits | extra).second) {
                ++tested;
                if (check(bits | extra)) {
                    std::cout << "FOUND attempted=" << attempts << " checked=" << tested << '\n';
                    print_host(host, bits | extra);
                    return 0;
                }
            }
            if (!extra) break;
        }
    }
    std::cout << "CLOSED attempted=" << attempts << " checked=" << tested << " best=" << best << '\n';
}
