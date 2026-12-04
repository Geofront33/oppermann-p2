import OppermannP2.HalfGreavesInitialBridge

/-! Reuse the sixteen exact early Greaves row certificates with any
checked marked-prime prefix. -/

namespace OppermannP2.HalfGreaves

open LegendreP2 Reduced
open LegendreP2.FiniteSieve.Packed (Pair)

set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

private theorem low_row_in_bits {r : Row} {n k : ℕ}
    (prefixError : MarkPrefixBound) (valid : ValidLow r)
    (leftScore : r.lo = k*128) (rightScore : r.hi = (k+1)*128)
    (packets : ℕ→Pair) (trace : ∀ j < packetCount r, packedRun r j = some (packets j))
    (margin : (0:ℤ) < ((baseWord r.lo r.bits*(Y r-256)/Y r:ℕ):ℤ) -
      replayMarkSum (Z r) (Y r) (cost r packets) - squareWords r.lo r.hi r.bits Grid.Q)
    (lower : 2^k-1 ≤ n) (upper : n ≤ 2^(k+1)-1) : HoldsAt n := by
  have p : 0 < (2:ℕ)^k := by positivity
  have q : 0 < (2:ℕ)^(k+1) := by positivity
  refine witness_low_with_prefix valid prefixError ?_ packets trace margin
  constructor
  · rw [leftScore,pow_mul]
    exact Nat.pow_le_pow_left (by omega) 128
  · rw [rightScore,pow_mul]
    exact Nat.pow_le_pow_left (by omega) 128

open private positive from OppermannP2.HalfGreavesInitial39Totals in
private abbrev positive39 := positive
open private positive from OppermannP2.HalfGreavesInitial40Totals in
private abbrev positive40 := positive
open private positive from OppermannP2.HalfGreavesInitial41Totals in
private abbrev positive41 := positive
open private positive from OppermannP2.HalfGreavesInitial42Totals in
private abbrev positive42 := positive
open private positive from OppermannP2.HalfGreavesInitial43Totals in
private abbrev positive43 := positive
open private positive from OppermannP2.HalfGreavesInitial44Totals in
private abbrev positive44 := positive
open private positive from OppermannP2.HalfGreavesInitial45Totals in
private abbrev positive45 := positive
open private positive from OppermannP2.HalfGreavesInitial46Totals in
private abbrev positive46 := positive
open private positive from OppermannP2.HalfGreavesInitial47Totals in
private abbrev positive47 := positive
open private positive from OppermannP2.HalfGreavesInitial48Totals in
private abbrev positive48 := positive
open private positive from OppermannP2.HalfGreavesInitial49Totals in
private abbrev positive49 := positive
open private positive from OppermannP2.HalfGreavesInitial50Totals in
private abbrev positive50 := positive
open private positive from OppermannP2.HalfGreavesInitial51Totals in
private abbrev positive51 := positive
open private positive from OppermannP2.HalfGreavesInitial52Totals in
private abbrev positive52 := positive
open private positive from OppermannP2.HalfGreavesInitial53Totals in
private abbrev positive53 := positive
open private positive from OppermannP2.HalfGreavesInitial54Totals in
private abbrev positive54 := positive

/-- Both half-intervals in the exact-group bridge to the ordinary first
Greaves row. All arithmetic and packed transitions come from the existing rows. -/
theorem initial_bridge_of_prefix (prefixError : MarkPrefixBound) {n : ℕ}
    (lower : 2^39-1≤n) (upper : n≤2^55-1) : HoldsAt n := by
  by_cases h40 : n≤2^40-1
  · exact low_row_in_bits (k:=39) prefixError Initial39.valid (by decide) (by decide)
      Initial39.packetState Initial39.packetTrace positive39 lower h40
  by_cases h41 : n≤2^41-1
  · exact low_row_in_bits (k:=40) prefixError Initial40.valid (by decide) (by decide)
      Initial40.packetState Initial40.packetTrace positive40 (by omega) h41
  by_cases h42 : n≤2^42-1
  · exact low_row_in_bits (k:=41) prefixError Initial41.valid (by decide) (by decide)
      Initial41.packetState Initial41.packetTrace positive41 (by omega) h42
  by_cases h43 : n≤2^43-1
  · exact low_row_in_bits (k:=42) prefixError Initial42.valid (by decide) (by decide)
      Initial42.packetState Initial42.packetTrace positive42 (by omega) h43
  by_cases h44 : n≤2^44-1
  · exact low_row_in_bits (k:=43) prefixError Initial43.valid (by decide) (by decide)
      Initial43.packetState Initial43.packetTrace positive43 (by omega) h44
  by_cases h45 : n≤2^45-1
  · exact low_row_in_bits (k:=44) prefixError Initial44.valid (by decide) (by decide)
      Initial44.packetState Initial44.packetTrace positive44 (by omega) h45
  by_cases h46 : n≤2^46-1
  · exact low_row_in_bits (k:=45) prefixError Initial45.valid (by decide) (by decide)
      Initial45.packetState Initial45.packetTrace positive45 (by omega) h46
  by_cases h47 : n≤2^47-1
  · exact low_row_in_bits (k:=46) prefixError Initial46.valid (by decide) (by decide)
      Initial46.packetState Initial46.packetTrace positive46 (by omega) h47
  by_cases h48 : n≤2^48-1
  · exact low_row_in_bits (k:=47) prefixError Initial47.valid (by decide) (by decide)
      Initial47.packetState Initial47.packetTrace positive47 (by omega) h48
  by_cases h49 : n≤2^49-1
  · exact low_row_in_bits (k:=48) prefixError Initial48.valid (by decide) (by decide)
      Initial48.packetState Initial48.packetTrace positive48 (by omega) h49
  by_cases h50 : n≤2^50-1
  · exact low_row_in_bits (k:=49) prefixError Initial49.valid (by decide) (by decide)
      Initial49.packetState Initial49.packetTrace positive49 (by omega) h50
  by_cases h51 : n≤2^51-1
  · exact low_row_in_bits (k:=50) prefixError Initial50.valid (by decide) (by decide)
      Initial50.packetState Initial50.packetTrace positive50 (by omega) h51
  by_cases h52 : n≤2^52-1
  · exact low_row_in_bits (k:=51) prefixError Initial51.valid (by decide) (by decide)
      Initial51.packetState Initial51.packetTrace positive51 (by omega) h52
  by_cases h53 : n≤2^53-1
  · exact low_row_in_bits (k:=52) prefixError Initial52.valid (by decide) (by decide)
      Initial52.packetState Initial52.packetTrace positive52 (by omega) h53
  by_cases h54 : n≤2^54-1
  · exact low_row_in_bits (k:=53) prefixError Initial53.valid (by decide) (by decide)
      Initial53.packetState Initial53.packetTrace positive53 (by omega) h54
  exact low_row_in_bits (k:=54) prefixError Initial54.valid (by decide) (by decide)
    Initial54.packetState Initial54.packetTrace positive54 (by omega) upper

#print axioms initial_bridge_of_prefix

end OppermannP2.HalfGreaves
