import OppermannP2.HalfTerminalQuadraticSquares
import LegendreP2.GreavesBank

/-! Use the checked reciprocal bank to bound repeated-factor charges by score bin. -/

namespace OppermannP2.HalfTerminalQuadratic.SquareBank

open Finset LegendreP2 LegendreP2.FiniteSieve HalfJoint
open Cutpoints (edge)
open LegendreP2.Greaves (score)
open LegendreP2.MarkBuckets (bucket)
open LegendreP2.Joint (squareWeight)
open LegendreP2.PrimeSquareDensity (smallPrimes)
open private score_range from LegendreP2.GreavesBank
open private le_up_mul from LegendreP2.Elementary
open private lt_edge from LegendreP2.JointWindow

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

private def cut (i : ℕ) : ℕ := 1600 + 16*i
private def leftEdge (i : ℕ) : ℕ := (#[
  5792, 6316, 6888, 7512, 8192, 8933, 9741, 10623,
  11585, 12633, 13777, 15024, 16384, 17866, 19483, 21247,
  23170, 25267, 27554, 30048, 32768, 35733, 38967, 42494,
  46340, 50535, 55108, 60096, 65536, 71467, 77935, 84989,
  92681, 101070, 110217, 120193, 131072, 142935, 155871, 169979,
  185363, 202140, 220435, 240387, 262144, 285870, 311743, 339958,
  370727, 404281, 440871, 480774, 524288, 571740, 623487, 679917,
  741455, 808562, 881743, 961548, 1048576, 1143480, 1246974, 1359834,
  1482910, 1617125, 1763487, 1923096, 2097152, 2286960, 2493948, 2719669,
  2965820, 3234250, 3526975, 3846193] : Array ℕ)[i]!
private abbrev scale : ℕ := 2^40

private theorem edges_checked : ∀ i : Fin 76, 0 < leftEdge i.val ∧
    leftEdge i.val ^ 128 ≤ 2 ^ cut i.val := by decide +kernel

private def price (i : ℕ) : ℕ := Elementary.up
  (scale * (Greaves.Bank.numbers (cut i) (cut (i+1))).1 * (cut (i+1)-800)) ((leftEdge i)^2)

private theorem price_total : (∑ i ∈ range 76, price i) ≤ 20985000000 := by
  decide +kernel

private theorem local_bound {J Y : ℝ} (trim : J-2*Y = 800) {i : ℕ} (hi : i<76) :
    (∑ p ∈ bucket (cut i) (cut (i+1)), squareWeight J Y (score p)/(p:ℝ)^2) ≤
      (price i:ℝ)/scale := by
  obtain ⟨pos, floor⟩ := edges_checked ⟨i,hi⟩
  have cap : cut (i+1) ≤ 2816 := by unfold cut; omega
  have coefficient : (0:ℝ) ≤ (cut (i+1):ℝ)-800 := by
    have : 800 ≤ cut (i+1) := by unfold cut; omega
    exact sub_nonneg.mpr (by exact_mod_cast this)
  have each (p : ℕ) (used : p ∈ bucket (cut i) (cut (i+1))) :
      squareWeight J Y (score p)/(p:ℝ)^2 ≤ ((cut (i+1):ℝ)-800)/(leftEdge i:ℝ)^2 := by
    obtain ⟨_,prime,lower,upper⟩ := mem_filter.mp used
    have goodFloor := (scored_iff (leftEdge i) (cut i)).mp floor
    have scoreCap := (lt_edge prime (cut (i+1):ℝ)).mpr upper
    have w : squareWeight J Y (score p) ≤ (cut (i+1):ℝ)-800 := by
      unfold squareWeight
      refine max_le coefficient ((min_le_right _ _).trans ?_)
      linarith only [trim,scoreCap]
    calc
      _ ≤ ((cut (i+1):ℝ)-800)/(p:ℝ)^2 := div_le_div_of_nonneg_right w (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left coefficient (by exact_mod_cast (pow_pos pos 2))
        (pow_le_pow_left₀ (by positivity) (goodFloor.trans lower) 2)
  calc
    _ ≤ ∑ _ ∈ bucket (cut i) (cut (i+1)), ((cut (i+1):ℝ)-800)/(leftEdge i:ℝ)^2 :=
      sum_le_sum each
    _ ≤ (price i:ℝ)/scale := by
      have count_eq : (Greaves.Bank.numbers (cut i) (cut (i+1))).1 =
          (bucket (cut i) (cut (i+1))).card :=
        congrArg Prod.fst (Greaves.Bank.numbers_eq cap)
      rw [sum_const,nsmul_eq_mul,←count_eq]
      have directed := le_up_mul
        (scale * (Greaves.Bank.numbers (cut i) (cut (i+1))).1 * (cut (i+1)-800))
        ((leftEdge i)^2) (pow_pos pos 2)
      have shift : 800 ≤ cut (i+1) := by unfold cut; omega
      have shiftReal : ((cut (i+1)-800:ℕ):ℝ) = (cut (i+1):ℝ)-800 := Nat.cast_sub shift
      have words : (scale:ℝ) * (Greaves.Bank.numbers (cut i) (cut (i+1))).1 *
          ((cut (i+1):ℝ)-800) ≤ (price i:ℝ)*(leftEdge i:ℝ)^2 := by
        rw [←shiftReal]
        exact_mod_cast directed
      have lp : (0:ℝ) < (leftEdge i)^2 := by exact_mod_cast (pow_pos pos 2)
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<scale)).mpr
      calc
        _ = ((scale:ℝ) * (Greaves.Bank.numbers (cut i) (cut (i+1))).1 *
            ((cut (i+1):ℝ)-800))/(leftEdge i:ℝ)^2 := by ring
        _ ≤ _ := (div_le_iff₀ lp).mpr words

/-- A single weighted square-prime estimate serves every rebate-800 score row. -/
theorem squareSum_le {J Y : ℝ} (trim : J-2*Y = 800) (T : ℕ) :
    squareSum 5793 J Y T ≤ 192/10000 := by
  classical
  let P := smallPrimes 5793 T
  let near := P.filter (· < 2^22)
  let far := P.filter (2^22 ≤ ·)
  let w (p : ℕ) := squareWeight J Y (score p)/(p:ℝ)^2
  let blocks := (range 76).biUnion fun i => bucket (cut i) (cut (i+1))
  have nonnegative (p : ℕ) : 0 ≤ w p := div_nonneg (le_max_left _ _) (sq_nonneg _)
  have edgeTop : edge (2816:ℕ) = (2:ℝ)^22 := by
    norm_num [edge, show (2816:ℝ)/128 = (22:ℕ) by norm_num, Real.rpow_natCast]
  have nearSubset : near ⊆ blocks := by
    intro p hp
    obtain ⟨inP, last⟩ := mem_filter.mp hp
    obtain ⟨_, prime, start⟩ := mem_filter.mp inP
    have first : edge (1600:ℕ) ≤ (p:ℝ) := by
      by_contra! below
      have listed : p ∈ Greaves.First.prior 1600 :=
        Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr below, prime⟩
      rw [HardReplay.cutoff_eq] at listed
      exact (Nat.mem_primesBelow.mp listed).1.not_ge (by exact_mod_cast start)
    have lastEdge : (p:ℝ) < edge (2816:ℕ) := by rw [edgeTop]; exact_mod_cast last
    obtain ⟨lo, hi⟩ := (score_range prime.pos).mpr ⟨first, lastEdge⟩
    let i := (smallScore p-1600)/16
    have index : i<76 := by unfold i; omega
    have within : cut i ≤ smallScore p ∧ smallScore p<cut (i+1) := by
      unfold i cut
      omega
    obtain ⟨low,high⟩ := (score_range prime.pos).mp within
    exact mem_biUnion.mpr ⟨i,mem_range.mpr index,
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor high.le)),prime,low,high⟩⟩
  have disjointBlocks : Set.PairwiseDisjoint (↑(range 76) : Set ℕ)
      (fun i => bucket (cut i) (cut (i+1))) := by
    intro a _ b _ different
    change Disjoint (bucket (cut a) (cut (a+1))) (bucket (cut b) (cut (b+1)))
    rw [Finset.disjoint_left]
    intro p pa pb
    obtain ⟨_,prime,alo,ahi⟩ := mem_filter.mp pa
    obtain ⟨_,_,blo,bhi⟩ := mem_filter.mp pb
    have ra := (score_range prime.pos).mpr ⟨alo,ahi⟩
    have rb := (score_range prime.pos).mpr ⟨blo,bhi⟩
    unfold cut at ra rb
    omega
  have nearBound : (∑ p ∈ near,w p) ≤ (20985000000:ℝ)/scale := by
    calc
      _ ≤ ∑ p ∈ blocks,w p := sum_le_sum_of_subset_of_nonneg nearSubset (fun p _ _ => nonnegative p)
      _ = ∑ i ∈ range 76,∑ p ∈ bucket (cut i) (cut (i+1)),w p := sum_biUnion disjointBlocks
      _ ≤ ∑ i ∈ range 76,(price i:ℝ)/scale :=
        sum_le_sum fun i hi => local_bound trim (mem_range.mp hi)
      _ ≤ _ := by
        rw [←sum_div, ←Nat.cast_sum]
        exact div_le_div_of_nonneg_right (by exact_mod_cast price_total) (by positivity)
  have farBound := weighted_prime_bound (J:=J) (Y:=Y) (b:=22) (by decide)
    (by rw [trim]; norm_num) far (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2.1)
    (fun _ hp => (mem_filter.mp hp).2)
  have split : P = near ∪ far := by
    ext p
    simp only [near,far,mem_union,mem_filter]
    constructor
    · intro present
      exact (lt_or_ge p (2^22)).imp (fun h => ⟨present,h⟩) (fun h => ⟨present,h⟩)
    · rintro (⟨present,_⟩ | ⟨present,_⟩) <;> exact present
  have disjointHalves : Disjoint near far := disjoint_left.mpr fun _ hn hf =>
    (mem_filter.mp hn).2.not_ge (mem_filter.mp hf).2
  change (∑ p ∈ P,w p) ≤ _
  rw [split,sum_union disjointHalves]
  rw [trim] at farBound
  exact (add_le_add nearBound farBound).trans (by norm_num)

def charge (hi : ℕ) : ℕ := Elementary.up (2^44*192) (10000*(hi-400))+1

theorem square_bound {n lo hi : ℕ} (large : 511 ≤ n)
    (lower : 29504 ≤ lo) (order : lo ≤ hi) (upper : hi ≤ 31296) (band : InFiniteScore lo hi n) :
    let T := (2:ℕ)^HalfGreaves.cubeExponent hi
    let H := 2*halfRadius n
    let Y := hi-400
    n^2+2*n < (T+1)^3 ∧
      (Grid.Q:ℝ)/H*(2*H*squareSum 5793 (2*hi:ℕ) Y T+4*(3*(Y:ℝ)-(2*hi:ℕ))*T)/Y ≤ charge hi := by
  have pos : 0 < hi-400 := by omega
  have trim : ((2*hi:ℕ):ℝ)-2*((hi-400:ℕ):ℝ) = 800 := by
    push_cast [Nat.cast_sub (by omega : 400 ≤ hi)]
    ring
  have round := FiniteTriangle.up_real (2^44*192) (10000*(hi-400)) (by positivity)
  have price : 2*(Grid.Q:ℝ)*(192/10000)/(hi-400:ℕ) ≤
      Elementary.up (2^44*192) (10000*(hi-400)) := by
    convert round using 1
    push_cast
    norm_num [Grid.Q, ←mul_div_assoc, div_div]
    field_simp [show ((hi-400:ℕ):ℝ) ≠ 0 by exact_mod_cast pos.ne']
    norm_num
  simpa only [charge,Nat.cast_add,Nat.cast_one] using
    square_loss_of_mass_bound large lower order upper band (denominator:=hi-400) pos le_rfl
      (by norm_num) (squareSum_le trim _) price

#print axioms squareSum_le
#print axioms square_bound

end OppermannP2.HalfTerminalQuadratic.SquareBank
