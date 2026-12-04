// Reprice the five-column rows using only the archived per-stage ceilings.
#include <optional>
#include <string_view>

#define main make_five_checkpoints_main
#include "../data/handoff-2026-12-03/five/terminal_checkedmass_layout_four.cpp"
#undef main

namespace {

using Entry = std::pair<int, i64>;
using Envelope = std::array<std::vector<std::vector<Entry>>, 2>;

const Entry *offerAt(const std::vector<Entry> &entries, int bound) {
  const auto end = std::upper_bound(entries.begin(), entries.end(), Entry{bound, INT64_MAX});
  return end == entries.begin() ? nullptr : &*std::prev(end);
}

int lastEligible(const Row &row, const std::vector<int> &lastStage) {
  return lastStage[(2 * row.high - row.y) / 2];
}

struct SharedHead {
  int firstAddress, tailAddress;
  std::vector<Entry> prices;
  i64 margin;
};

const Entry *headOffer(const Row &row, int k, int cap, const std::vector<int> &lastStage,
                      const std::vector<std::vector<Entry>> &prices) {
  const int address = k + 1 + E - row.low;
  return offerAt(prices[address], std::min({cap, lastEligible(row, lastStage), lastStage[k]}));
}

std::optional<SharedHead> checkSharedHead(std::vector<Row> &rows, int first, int past,
                                          int sharedLength, int cap, i64 reserve, const Envelope &envelope,
                                          const std::vector<int> &lastStage, const Vec &negative,
                                          bool alignLow = false) {
  const Row &early = rows[first], &late = rows[past - 1];
  const int span = early.high - early.low;
  if (late.high - late.low != span) return std::nullopt;
  const int room = std::min(cap, lastEligible(early, lastStage));
  const int tailAddress = span == 16 ? 15474 : 13138;
  const int firstAddress = std::max(Z + 1 + E - late.low, tailAddress - sharedLength);
  const int lastAddress = E - 416 + span;
  const auto &prices = envelope[span == 16];
  SharedHead shared{firstAddress, tailAddress, {}, INT64_MAX};
  shared.prices.reserve(lastAddress - firstAddress + 1);
  for (int address = firstAddress; address <= lastAddress; ++address) {
    const int firstAllowedLeft = E + 1 + Z - address;
    const int firstReading = std::max(0, (firstAllowedLeft - early.low + span - 1) / span);
    const int earliestScore = address - (E - (early.low + span * firstReading)) - 1;
    const auto *offer = offerAt(prices[address], std::min(room, lastStage[earliestScore]));
    if (offer == nullptr) return std::nullopt;
    shared.prices.push_back(*offer);
  }
  std::vector<i64> aligned(3200);
  if (alignLow) {
    for (int index = first; index < past; ++index) {
      const auto &row = rows[index];
      for (int k = Z; k < 3200 && k + 1 + E - row.low < firstAddress; ++k) {
        const auto *offer = headOffer(row, k, cap, lastStage, prices);
        if (offer == nullptr) return std::nullopt;
        aligned[k] = std::max(aligned[k], offer->second);
      }
    }
  }
  for (int index = first; index < past; ++index) {
    auto &row = rows[index];
    for (int k = Z; k < row.y; ++k) {
      const int address = k + 1 + E - row.low;
      if (alignLow && address < firstAddress && k < 3200) {
        row.fee[k - Z] = ceildiv(aligned[k], row.y);
        continue;
      }
      const auto *offer = address < firstAddress
          ? headOffer(row, k, cap, lastStage, prices)
          : &shared.prices[address - firstAddress];
      if (offer == nullptr) return std::nullopt;
      row.fee[k - Z] = ceildiv(offer->second, row.y);
    }
    shared.margin = std::min(shared.margin, fixedMargin(row, negative, {}));
    if (shared.margin <= reserve) return std::nullopt;
  }
  return shared;
}

i128 upWide(i128 a, i128 b) {
  return a/b + (a%b!=0);
}

void checkInitialMass() {
  i128 total = 0;
  for (const auto *file : {"oppermann-five-mass-low.txt", "oppermann-five-mass-medium.txt"}) {
    std::ifstream stream(file);
    i64 value;
    if (!stream) throw std::runtime_error("missing initial reciprocal masses");
    while (stream >> value) total += value;
    if (!stream.eof()) throw std::runtime_error("invalid initial reciprocal masses");
  }
  if (total >= (i128(1) << 70)) throw std::logic_error("initial rounding exceeds the reserved unit");
}

i64 centeredTicks(i64 score) {
  if (score<3584) return 50000000;
  return std::min<i64>(66000000, 21100000+upWide(i128(4)*69315*score*1000000000000LL,
      i128(1280000000) << std::min<i64>(80,score/256)));
}

i64 exactAbel(i64 k, i64 fee, i64 next) {
  return upWide(i128(fee)*(6*k*k-3*k+2),6*k*k*k) +
      upWide(i128(std::max<i64>(0,fee-next))*centeredTicks(k+1),1000000000000LL) +
      upWide(std::max<i64>(0,next-fee),12001);
}

struct CommonAbel {
  std::array<i128,9> moments{};
  i128 fall = 0, rise = 0;
  int count = 0;

  i64 price(int height, int shift) const {
    i128 sum = 0, power = 1;
    for (const auto coefficient : moments) {
      sum += coefficient*power;
      power *= -shift;
    }
    const i128 scale = i128(1000)*1000000000000000000ULL;
    return upWide(sum,height*scale) + upWide(fall,i128(height)*1000000000000LL) +
        upWide(rise,i128(height)*12001) + 6*count;
  }
};

CommonAbel makeCommonAbel(const SharedHead &plan, int offset, int length, int firstScore,
                         int lastShift, bool tail) {
  CommonAbel result;
  result.count = length;
  const i128 scale = i128(1000)*1000000000000000000ULL;
  for (int j = 0; j < length; ++j) {
    const int score = firstScore+j;
    const i64 current = plan.prices[offset+j].second;
    const i64 next = (offset+j+1 < int(plan.prices.size()) ? plan.prices[offset+j+1].second : 0);
    i128 power = score;
    const i128 numerator = scale*current;
    for (int m = 0; m < 9; ++m) {
      result.moments[m] += m % 2 == 0 ? upWide(numerator,power) : numerator/power;
      power = power<=numerator/score ? power*score : numerator+1;
    }
    const int ticksStart = score+1;
    const int checkpoint = std::min(ticksStart+lastShift,256*(ticksStart/256+1)-1);
    const i64 upperTicks = tail ? 21107000 : centeredTicks(checkpoint);
    result.fall += i128(std::max<i64>(0,current-next))*upperTicks;
    result.rise += std::max<i64>(0,next-current);
  }
  return result;
}

std::pair<i64,i64> compareAbelBudget(const SharedHead &plan, const std::vector<Row> &rows, int first, int past) {
  const int count = plan.tailAddress-plan.firstAddress;
  const int start = plan.firstAddress + rows[first].low-E-1;
  if (start < 3584) throw std::logic_error("middle budget crosses small score");
  const auto middle = makeCommonAbel(plan, 0, count, start, rows[past-1].low-rows[first].low, false);
  const auto tail = makeCommonAbel(plan,count,int(plan.prices.size())-count,7921,0,true);
  i64 low = INT64_MAX, maxLoss = 0;
  for (int i = first; i < past; ++i) {
    const Row &r = rows[i];
    const int firstMiddle = plan.firstAddress + r.low-E-1;
    const int firstTail = plan.tailAddress + r.low-E-1;
    i64 exact=0;
    for (int k=firstMiddle;k<r.y;++k)
      exact += exactAbel(k,r.fee[k-Z],k+1<r.y ? r.fee[k+1-Z] : 0);
    const i64 fee = middle.price(r.y,r.low-rows[first].low) +
                    tail.price(r.y,firstTail-7921);
    const i64 loss = fee-exact;
    if (loss<0) throw std::logic_error("computed non-upper Abel budget");
    maxLoss = std::max(maxLoss,loss);
    // At most 1,312 rounded initial terms, with total reciprocal mass below one.
    low = std::min(low,plan.margin-loss-1313);
  }
  return {low,maxLoss};
}

void sharedHeadBands(std::vector<Row> &rows, const Envelope &envelope,
                     const std::vector<int> &lastStage, const Vec &negative,
                     int sharedLength, i64 reserve, bool alignLow, bool moments) {
  constexpr int cap = 2428;
  if (moments) checkInitialMass();
  const int past = static_cast<int>(rows.size());
  int first = 39;
  int groups = 0;
  i64 minimumMomentMargin = INT64_MAX, maximumFeeIncrease = 0;
  i64 headReceipts = 0, originalHeadReceipts = 0, minimum = INT64_MAX;
  std::cout << "first_row\tpast_row\tleft\tright\tfirst_address\ttail_address\tmargin\n";
  while (first < past) {
    int count = 1;
    auto best = checkSharedHead(rows, first, first + count, sharedLength, cap, reserve,
                                envelope, lastStage, negative, alignLow);
    if (!best) throw std::logic_error("nonpositive one-row envelope");
    while (first + 2 * count <= past) {
      auto candidate = checkSharedHead(rows, first, first + 2 * count, sharedLength, cap, reserve,
                                       envelope, lastStage, negative, alignLow);
      if (!candidate) break;
      best = std::move(candidate);
      count *= 2;
    }
    for (int i = first; i < first + count; ++i) {
      const int firstPrivate = Z + 1 + E - rows[i].low;
      originalHeadReceipts += best->tailAddress - firstPrivate;
      headReceipts += std::max(0, best->firstAddress - firstPrivate);
    }
    headReceipts += best->tailAddress - best->firstAddress;
    minimum = std::min(minimum, best->margin);
    std::cout << first << '\t' << first + count << '\t' << rows[first].low << '\t'
              << rows[first + count - 1].high << '\t' << best->firstAddress << '\t'
              << best->tailAddress << '\t' << best->margin << '\n';
    if (moments) {
      const auto repriced = checkSharedHead(rows, first, first + count, sharedLength, cap, reserve,
                                            envelope, lastStage, negative, alignLow);
      if (!repriced) throw std::logic_error("shared band no longer prices");
      const auto [lowerMargin, extraFee] = compareAbelBudget(*repriced, rows, first, first + count);
      minimumMomentMargin = std::min(minimumMomentMargin, lowerMargin);
      maximumFeeIncrease = std::max(maximumFeeIncrease, extraFee);
    }
    first += count;
    ++groups;
  }
  std::cout << "Original head receipts\t" << originalHeadReceipts << '\n'
            << "Shared head receipts before cross-band deduplication\t" << headReceipts << '\n'
            << "Minimum exact integer margin\t" << minimum << '\n';
  if (alignLow) std::cout << "Common low price groups\t" << groups << '\n';
  if (moments) {
    std::cout << "Minimum margin with shared moment budgets\t" << minimumMomentMargin << '\n'
              << "Maximum increase from shared Abel budgets\t" << maximumFeeIncrease << '\n';
    if (minimumMomentMargin <= 0) throw std::logic_error("nonpositive moment margin");
  }
}

void writePilot(const std::string &prefix, std::vector<Row> &rows, const Envelope &envelope,
                const std::vector<int> &lastStage, const Vec &negative) {
  constexpr int firstRow = 39, pastRow = 43, sharedLength = 4096, cap = 2428;
  const auto band = checkSharedHead(rows, firstRow, pastRow, sharedLength, cap, 0,
                                   envelope, lastStage, negative);
  if (!band || band->firstAddress != 11378 || band->tailAddress != 15474)
    throw std::logic_error("unexpected four-row middle pilot");
  std::ofstream stageFile(prefix + "-stages.bin", std::ios::binary);
  std::ofstream ceilingFile(prefix + "-ceilings.bin", std::ios::binary);
  const auto writeWord = [](std::ostream &file, uint64_t n) {
    for (int byte = 0; byte < 8; ++byte)
      file.put(static_cast<char>((n >> (8 * byte)) & 255));
  };
  int maxStage = 0;
  for (int address = band->firstAddress; address < band->tailAddress; ++address) {
    const auto [stage, ceiling] = band->prices[address - band->firstAddress];
    writeWord(stageFile, stage);
    writeWord(ceilingFile, ceiling);
    maxStage = std::max(maxStage, stage);
  }
  if (!stageFile || !ceilingFile) throw std::runtime_error("could not write middle pilot");
  std::cout << "address range [" << band->firstAddress << ',' << band->tailAddress
            << "), max stage " << maxStage << ", exact minimum margin " << band->margin << '\n';
}

}  // namespace

int main(int argc, char **argv) {
  auto rows = fixedRows();
  const auto groups = descriptor_tape();
  Vec positive(S + 1), negative(S + 1);
  std::ifstream base("lean-hard.bin", std::ios::binary);
  base.read(reinterpret_cast<char *>(positive.data()), positive.size() * sizeof(i64));
  base.read(reinterpret_cast<char *>(negative.data()), negative.size() * sizeof(i64));
  if (!base) throw std::runtime_error("short hard table");
  for (auto &value : negative) value = -value;

  Envelope envelope{
      std::vector<std::vector<Entry>>(S + 1), std::vector<std::vector<Entry>>(S + 1)};
  for (int stage = 0; stage <= 2428; ++stage) {
    std::ifstream input("limits/" + std::to_string(stage) + ".bin", std::ios::binary);
    if (!input) throw std::runtime_error("missing stage ceiling");
    unsigned char word[11];
    while (input.read(reinterpret_cast<char *>(word), sizeof word)) {
      const int span = word[0], address = int(word[1]) + 256 * int(word[2]);
      uint64_t ceiling = 0;
      for (int byte = 0; byte < 8; ++byte) ceiling |= uint64_t(word[byte + 3]) << (8 * byte);
      if ((span != 4 && span != 16) || address > S || ceiling > INT64_MAX)
        throw std::runtime_error("invalid stage ceiling");
      const auto ceilingWord = static_cast<i64>(ceiling);
      auto &entries = envelope[span == 16][address];
      if (entries.empty() || ceilingWord < entries.back().second) entries.emplace_back(stage, ceilingWord);
    }
    if (!input.eof() || input.gcount()) throw std::runtime_error("incomplete stage ceiling");
  }

  std::vector<int> levels{0};
  for (const auto &group : groups) levels.push_back(group.score);
  if (!std::is_sorted(levels.begin(), levels.end())) throw std::runtime_error("unordered stages");
  std::vector<int> lastStage(S + 1);
  for (int k = 0; k <= S; ++k)
    lastStage[k] = static_cast<int>(std::upper_bound(levels.begin(), levels.end(), k) - levels.begin()) - 1;

  if (2 <= argc && argc <= 6 && std::string_view(argv[1]) == "--shared-head") {
    const int sharedLength = 3 <= argc ? std::stoi(argv[2]) : S;
    const i64 reserve = 4 <= argc ? std::stoll(argv[3]) : 0;
    const bool alignLow = 5 <= argc;
    const bool moments = argc == 6;
    if (alignLow && std::string_view(argv[4]) != "--align-low")
      throw std::invalid_argument("expected --align-low");
    if (moments && std::string_view(argv[5]) != "--moments")
      throw std::invalid_argument("expected --moments");
    if (sharedLength < 0 || sharedLength > S) throw std::invalid_argument("shared length out of range");
    if (reserve < 0) throw std::invalid_argument("negative margin reserve");
    sharedHeadBands(rows, envelope, lastStage, negative, sharedLength, reserve, alignLow, moments);
    return 0;
  }
  if (argc == 3 && std::string_view(argv[1]) == "--shared-middle-pilot") {
    writePilot(argv[2], rows, envelope, lastStage, negative);
    return 0;
  }
  if (argc != 1) throw std::invalid_argument("expected --shared-head, --shared-middle-pilot, or no argument");

  const std::vector<Mass> unusedBank;
  std::cout << "cap\tcomplete\tpositive\tseam_end\tmin_margin\tmin_at\n";
  for (const int cap : {2160, 2208, 2220, 2246, 2260, 2300, 2340, 2380, 2400, 2428}) {
    int complete = 0, positiveRows = 0, seamEnd = 26576, leastRow = 0;
    i64 minimum = INT64_MAX;
    for (auto &row : rows) {
      const auto &prices = envelope[row.high - row.low == 16];
      const int room = lastEligible(row, lastStage);
      bool enough = true;
      for (int k = Z; k < row.y; ++k) {
        const auto &entries = prices[k + 1 + (E - row.low)];
        const int bound = std::min({cap, room, lastStage[k]});
        const auto *offer = offerAt(entries, bound);
        if (offer == nullptr) {
          enough = false;
          break;
        }
        row.fee[k - Z] = ceildiv(offer->second, row.y);
      }
      if (!enough) continue;
      ++complete;
      const i64 margin = fixedMargin(row, negative, unusedBank);
      if (margin > 0) {
        ++positiveRows;
        if (row.low == seamEnd) seamEnd = row.high;
      }
      if (margin < minimum) {
        minimum = margin;
        leastRow = row.low;
      }
    }
    std::cout << cap << '\t' << complete << '\t' << positiveRows << '\t' << seamEnd << '\t';
    if (complete) std::cout << minimum << '\t' << leastRow << '\n';
    else std::cout << "-\t-\n";
  }
}
