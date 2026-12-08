// Exhaustive completions of a labelled host with two fixed seven-point anchors.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

#ifdef __BMI2__
#include <immintrin.h>
#endif

namespace {
using Word = std::uint64_t;
using Clock = std::chrono::steady_clock;
constexpr int target = 7, type_count = 456, local_arcs = 21;

struct Partial {
    Word mask;
    Word bits;
    auto operator<=>(const Partial&) const = default;
};

struct Projection {
    Word global;
    unsigned local;
    unsigned fixed;

    unsigned label(Word completion) const {
#ifdef __BMI2__
        return fixed | _pdep_u32(static_cast<unsigned>(_pext_u64(completion, global)), local);
#else
        auto host = global;
        auto inside = local;
        unsigned word = fixed;
        while (host) {
            if (completion & (host & -host)) word |= inside & -inside;
            host &= host - 1;
            inside &= inside - 1;
        }
        return word;
#endif
    }
};

std::array<bool, type_count> required_types(std::istream& representatives, bool source_free) {
    std::array<bool, type_count> required{};
    for (auto& flag : required) {
        unsigned code;
        if (!(representatives >> code) || code >= (1U << local_arcs)) {
            throw std::invalid_argument("invalid representative list");
        }
        std::array<int, target> out{};
        int bit = 0;
        for (int i = 0; i < target; ++i) {
            for (int j = i+1; j < target; ++j, ++bit) ++out[(code >> bit) & 1 ? i : j];
        }
        flag = !source_free || std::ranges::max(out) != target-1;
    }
    if (std::ranges::count(required, true) != (source_free ? 400 : type_count)) {
        throw std::invalid_argument("wrong number of required types");
    }
    return required;
}

class Search {
public:
    Search(const std::vector<std::uint16_t>& catalog, std::string cube,
           const std::array<bool, type_count>& required, int seconds)
        : catalog_(catalog), cube_(std::move(cube)), required_(required),
          required_count_(static_cast<int>(std::ranges::count(required, true))),
          deadline_(Clock::now() + std::chrono::seconds(seconds)) {
        int size = 0;
        while (size * (size-1) / 2 < static_cast<int>(cube_.size())) ++size;
        if (size < target || size > 13 || size * (size-1) / 2 != static_cast<int>(cube_.size()) ||
            cube_.find_first_not_of("01?") != std::string::npos) {
            throw std::invalid_argument("invalid cube");
        }
        std::array<std::array<int, 13>, 13> edge{};
        int position = 0;
        for (int i = 0; i < size; ++i) {
            for (int j = i+1; j < size; ++j) edge[i][j] = position++;
        }
        std::vector<int> unknown(cube_.size(), -1);
        for (std::size_t i = 0; i < cube_.size(); ++i) {
            if (cube_[i] == '?') unknown[i] = free_++;
        }
        if (free_ > 42) throw std::invalid_argument("too many free arcs");
        std::array<int, target> vertices{};
        auto subsets = [&](auto&& self, int filled, int first) -> void {
            if (filled != target) {
                for (int v = first; v <= size - (target - filled); ++v) {
                    vertices[filled] = v;
                    self(self, filled+1, v+1);
                }
                return;
            }
            Projection projection{};
            unsigned bit = 1;
            for (int i = 0; i < target; ++i) {
                for (int j = i+1; j < target; ++j, bit <<= 1) {
                    const int index = edge[vertices[i]][vertices[j]];
                    if (unknown[index] >= 0) {
                        projection.global |= Word{1} << unknown[index];
                        projection.local |= bit;
                    } else if (cube_[index] == '1') {
                        projection.fixed |= bit;
                    }
                }
            }
            projections_.push_back(projection);
        };
        subsets(subsets, 0, 0);
    }

    using Families = std::vector<std::vector<Partial>>;

    Families prepare(int count) {
        std::array<Word, type_count> mass{};
        for (const auto& projection : projections_) {
            const unsigned mask = projection.local;
            const Word weight = Word{1} << (local_arcs - std::popcount(mask));
            for (unsigned bits = 0;; bits = (bits-mask) & mask) {
                mass[catalog_[projection.fixed | bits]] += weight;
                if (bits == mask) break;
            }
            if (Clock::now() >= deadline_) return {};
        }
        std::vector<int> rank;
        for (int i = 0; i < type_count; ++i) if (required_[i]) rank.push_back(i);
        std::ranges::stable_sort(rank, {}, [&](int i) { return mass[i]; });
        rare_ = {rank[0], rank[1]};
        rank.resize(count);
        Families placements(count);
        std::array<int, type_count> family;
        family.fill(-1);
        for (int i = 0; i < count; ++i) family[rank[i]] = i;
        for (const auto& projection : projections_) {
            const Word mask = projection.global;
            for (Word bits = 0;; bits = (bits-mask) & mask) {
                const int index = family[catalog_[projection.label(bits)]];
                if (index >= 0) placements[index].push_back({mask,bits});
                if (bits == mask) break;
            }
            if (Clock::now() >= deadline_) return {};
        }
        for (auto& items : placements) {
            std::ranges::sort(items);
            items.erase(std::unique(items.begin(), items.end()), items.end());
        }
        counts_ = {placements[0].size(), placements[1].size()};
        filters_ = rank;
        return placements;
    }

    std::string run(bool estimate) {
        const auto placements = prepare(2);
        if (placements.empty()) return "timeout";
        if (placements[0].empty()) return "closed";
        std::vector<Partial> joint;
        for (const auto& a : placements[0]) {
            for (const auto& b : placements[1]) {
                if ((a.bits ^ b.bits) & (a.mask & b.mask)) continue;
                const Word mask = a.mask | b.mask;
                if (estimate) {
                    ++joint_count_;
                    upper_ += Word{1} << (free_ - std::popcount(mask));
                } else {
                    joint.push_back({mask, a.bits | b.bits});
                }
            }
            if (Clock::now() >= deadline_) return "timeout";
        }
        if (estimate) return "estimated";
        std::ranges::sort(joint);
        joint.erase(std::unique(joint.begin(), joint.end()), joint.end());
        joint_count_ = joint.size();
        for (const auto& item : joint) upper_ += Word{1} << (free_ - std::popcount(item.mask));
        if (free_ > 30) return "completion_limit";
        std::vector<Word> seen(((Word{1} << free_) + 63) / 64);
        const Word full = (Word{1} << free_) - 1;
        // A point covered by several joined placements only needs one coverage check.
        for (const auto& placement : joint) {
            const Word mask = full ^ placement.mask;
            for (Word bits = 0;; bits = (bits-mask) & mask) {
                const Word candidate = placement.bits | bits;
                const Word bit = Word{1} << (candidate & 63);
                auto& bucket = seen[candidate >> 6];
                if (!(bucket & bit)) {
                    bucket |= bit;
                    ++checked_;
                    if (score(candidate)) return "found";
                    if ((checked_ & 2047U) == 0 && Clock::now() >= deadline_) return "timeout";
                }
                if (bits == mask) break;
            }
            if (Clock::now() >= deadline_) return "timeout";
        }
        return "closed";
    }

    std::string sieve(int low, Word start, Word limit, int count) {
        if (low < 6 || low > 26 || low > free_) throw std::invalid_argument("invalid shard width");
        const Word shard_count = Word{1} << (free_ - low);
        if (!limit || start >= shard_count || limit > shard_count - start) {
            throw std::invalid_argument("invalid shard range");
        }
        first_shard_ = start;
        const auto families = prepare(count);
        if (families.empty()) return "timeout";
        const Word low_mask = (Word{1} << low) - 1;
        const Word word_mask = low_mask >> 6;
        std::array<std::array<Word, 64>, 64> within_word{};
        for (unsigned mask = 0; mask < 64; ++mask) {
            for (unsigned value = 0; value < 64; ++value) within_word[mask][value & mask] |= Word{1} << value;
        }
        std::vector<Word> found(word_mask+1), next(word_mask+1);
        std::vector<Partial> active;
        std::vector<Word> sparse;
        auto inspect = [&](Word candidate) {
            ++checked_;
            return score(candidate);
        };
        for (Word shard = start; shard < start + limit; ++shard) {
            if (Clock::now() >= deadline_) return "timeout";
            const Word high = shard << low;
            std::ranges::fill(found, ~Word{0});
            Word remaining = Word{1} << low;
            bool sparse_mode = false;
            for (const auto& placements : families) {
                active.clear();
                Word writes = 0;
                for (const auto& cube : placements) {
                    if ((high ^ cube.bits) & cube.mask & ~low_mask) continue;
                    active.push_back({cube.mask & low_mask, cube.bits & low_mask});
                    writes += Word{1} << std::popcount(word_mask & ~(cube.mask >> 6));
                }
                if (active.empty()) {
                    remaining = 0;
                    sparse.clear();
                    break;
                }
                if (!sparse_mode && remaining * active.size() < found.size() + writes / 3) {
                    sparse_mode = true;
                    sparse.clear();
                    for (Word word = 0; word < found.size(); ++word) {
                        for (Word set = found[word]; set; set &= set-1) {
                            sparse.push_back((word << 6) | std::countr_zero(set));
                        }
                    }
                }
                if (sparse_mode) {
                    std::erase_if(sparse, [&](Word candidate) {
                        return std::ranges::none_of(active, [&](const Partial& cube) {
                            return ((candidate ^ cube.bits) & cube.mask) == 0;
                        });
                    });
                    if (sparse.empty()) break;
                    continue;
                }
                for (const auto& cube : active) {
                    const Word conditional = within_word[cube.mask & 63][cube.bits & 63];
                    const Word fixed = cube.bits >> 6;
                    const Word free_words = word_mask & ~(cube.mask >> 6);
                    for (Word choice = 0;; choice = (choice-free_words) & free_words) {
                        next[fixed | choice] |= conditional;
                        if (choice == free_words) break;
                    }
                }
                remaining = 0;
                for (std::size_t word = 0; word < found.size(); ++word) {
                    found[word] &= next[word];
                    remaining += std::popcount(found[word]);
                    next[word] = 0;
                }
                if (!remaining) break;
            }
            if (sparse_mode) {
                for (const auto candidate : sparse) {
                    if (inspect(high | candidate)) return "found";
                    if ((checked_ & 2047U) == 0 && Clock::now() >= deadline_) return "timeout";
                }
            } else if (remaining) {
                for (Word word = 0; word < found.size(); ++word) {
                    for (Word set = found[word]; set; set &= set-1) {
                        if (inspect(high | (word << 6) | std::countr_zero(set))) return "found";
                        if ((checked_ & 2047U) == 0 && Clock::now() >= deadline_) return "timeout";
                    }
                }
            }
            ++shards_done_;
        }
        return start == 0 && limit == shard_count ? "closed" : "shards_closed";
    }

    void report(const std::string& status) const {
        std::string bits = cube_;
        int position = 0;
        for (auto& bit : bits) if (bit == '?') bit = (best_bits_ >> position++) & 1 ? '1' : '0';
        std::cout << "{\"status\":\"" << status << "\",\"free\":" << free_
                  << ",\"rare\":[" << rare_[0] << ',' << rare_[1]
                  << "],\"placements\":[" << counts_[0] << ',' << counts_[1]
                  << "],\"joint\":" << joint_count_ << ",\"completion_upper\":" << upper_
                  << ",\"checked\":" << checked_ << ",\"best\":" << best_
                  << ",\"required\":" << required_count_ << ",\"first_shard\":" << first_shard_
                  << ",\"shards_done\":" << shards_done_ << ",\"filters\":[";
        for (std::size_t i = 0; i < filters_.size(); ++i) {
            if (i) std::cout << ',';
            std::cout << filters_[i];
        }
        std::cout << "],\"bits\":\"" << bits << "\"}\n";
    }

private:
    bool score(Word bits) {
        std::array<bool, type_count> seen{};
        int coverage = 0;
        for (const auto& p : projections_) {
            const auto type = catalog_[p.label(bits)];
            if (!seen[type] && required_[type]) {
                seen[type] = true;
                ++coverage;
            }
        }
        if (coverage > best_) {
            best_ = coverage;
            best_bits_ = bits;
        }
        return coverage == required_count_;
    }

    const std::vector<std::uint16_t>& catalog_;
    std::string cube_;
    std::array<bool, type_count> required_;
    int required_count_, free_ = 0, best_ = 0;
    Clock::time_point deadline_;
    std::vector<Projection> projections_;
    std::array<int, 2> rare_{};
    std::array<std::size_t, 2> counts_{};
    std::vector<int> filters_;
    std::size_t joint_count_ = 0;
    Word upper_ = 0, checked_ = 0, best_bits_ = 0;
    Word first_shard_ = 0, shards_done_ = 0;
};
}  // namespace

int main(int argc, char** argv) {
    if (argc != 7 && argc != 11) return 2;
    std::ifstream input(argv[1], std::ios::binary), representatives(argv[2]);
    std::vector<std::uint16_t> catalog(1U << local_arcs);
    input.read(reinterpret_cast<char*>(catalog.data()), catalog.size() * sizeof(catalog[0]));
    if (!input || input.peek() != std::ifstream::traits_type::eof() ||
        std::ranges::any_of(catalog, [](int type) { return type >= type_count; })) return 3;
    const std::string mode(argv[4]), command(argv[6]);
    if ((mode != "source-free" && mode != "all") ||
        (argc == 7 && command != "search" && command != "estimate") ||
        (argc == 11 && command != "sieve")) return 2;
    const int seconds = std::stoi(argv[5]);
    if (seconds < 1) return 2;
    Search search(catalog, argv[3], required_types(representatives, mode == "source-free"), seconds);
    if (argc == 11) {
        const int count = std::stoi(argv[10]);
        if (count < 2 || count > 32) return 2;
        search.report(search.sieve(std::stoi(argv[7]), std::stoull(argv[8]), std::stoull(argv[9]), count));
    } else {
        search.report(search.run(command == "estimate"));
    }
}
