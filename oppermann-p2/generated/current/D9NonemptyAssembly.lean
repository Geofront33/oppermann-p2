import D9NonemptyIdentitySplit
import JointPivotActual1000
import CompleteComparisonPayment

/-! Assemble the complete nonempty identity sum from the four price
families for any admissible split. -/
namespace OppermannP2.D9NonemptyAssembly

open Finset Real LegendreP2
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open TentTailCount (reference logReference cutoff)
open TailHeight (height2 height2_log)
open PrefixCrossedMomentsAudit (dyad)
open HeadTailBoxKernel (tailFee)
open ScoreSieveWordMasks (comparisonCost)
open ScoreSieveShiftedMass (shiftWidth)
open ShiftedTailTransport (comparisonAddressSize tailRowsAt payoffAt)
open D9Ray1230Assembly (admissibleTerminal Chart nonemptyCuts sumMean)
open D9SplitChart (mainBoxes)
open D9Ray1077Assembly (radiusVolume)
open D9SplitFold (nonemptyLow nonemptyColumns)
open D9NonemptyIdentity1077 (group positiveFactor inverseFactor tailFactor)
open D9NonemptyIdentitySplit (boxNorm)
open CompleteSincCorrelation (diagonalFactor)
open ActualMarkedIdentityBox (guardedEnergy)
open private abs_mean_le from ShiftedFoldPaid
open private comparison_nonneg from D9NonemptyIdentity1077
open CompleteComparisonPayment (comparisonFee)
open JointPivotActual1000 (LowPositiveAt lowBoxesAt)
open scoped Classical

noncomputable section

def diagonalAt (n : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (r : ℝ) (k : Cell) : ℝ :=
  boxNorm n b (2^k.1) (nonemptyColumns n b terminal k)*diagonalFactor (2^k.1) (2^k.2) r

def paidDiagonalAt (n A B : ℕ) (b : ℝ) (terminal : ℕ → ℤ) : ℝ :=
  comparisonFee n*(halfRadius (B-A):ℝ)*
    ∑ k∈mainBoxes n b terminal,diagonalAt n b terminal (halfRadius (B-A):ℝ) k

def highBoxesAt (n : ℕ) (b : ℝ) (terminal : ℕ → ℤ) : Finset Cell :=
  (mainBoxes n b terminal).filter fun k => 0.426*height2 n ≤ (k.1:ℝ)

def highPositiveAt (n A B : ℕ) (b : ℝ) (terminal : ℕ → ℤ) : ℝ :=
  comparisonFee n*(halfRadius (B-A):ℝ)*
    (∑ k∈highBoxesAt n b terminal, boxNorm n b (2^k.1) (nonemptyColumns n b terminal k)*
      positiveFactor (2^k.1) (2^k.2) (reference n) (log 2/2))

def inverseTailAt (n A B : ℕ) (b : ℝ) (terminal : ℕ → ℤ) : ℝ :=
  comparisonFee n*(halfRadius (B-A):ℝ)*
    (∑ k∈mainBoxes n b terminal, (boxNorm n b (2^k.1) (nonemptyColumns n b terminal k)*
      inverseFactor (2^k.1) (2^k.2) (reference n)+
      4*tailFactor (2^k.1) (2^k.2) (reference n) (halfRadius (B-A):ℝ)))

theorem nonempty_on_ray_from_support_at {n A B : ℕ} {terminal : ℕ → ℤ} {b lowCap highCap inverseCap : ℝ} (theta : Theta4)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 216 ≤ height2 n) (bMin : 0.4 ≤ b) (bMax : b ≤ 0.4444) (large : 3 ≤ cutoff n) (choices : admissibleTerminal n terminal)
    (radius : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ))
    {diagonalCap : ℝ} (diag : paidDiagonalAt n A B b terminal ≤ diagonalCap*radiusVolume n A B)
    (chart : Chart n) (low : LowPositiveAt n A B b lowCap terminal chart)
    (hi : highPositiveAt n A B b terminal ≤ highCap*radiusVolume n A B)
    (inv : inverseTailAt n A B b terminal ≤ inverseCap*radiusVolume n A B) :
    |sumMean n (mainBoxes n b terminal) (fun k s => nonemptyLow n A B s b terminal k chart)| ≤
      (diagonalCap+highCap+lowCap+inverseCap)*radiusVolume n A B := by
  let h := height2 n
  let X := reference n
  let r : ℝ := halfRadius (B-A)
  let V := Volume.sieveVolume (cutoff n)
  let K := mainBoxes n b terminal
  let H := highBoxesAt n b terminal
  let L := lowBoxesAt n b terminal
  let J := comparisonFee n
  let eta (k : Cell) := boxNorm n b (2^k.1) (nonemptyColumns n b terminal k)
  let D := diagonalAt n b terminal r
  let P (k : Cell) := eta k*positiveFactor (2^k.1) (2^k.2) X (log 2/2)
  let Q (k : Cell) := eta k*inverseFactor (2^k.1) (2^k.2) X+4*tailFactor (2^k.1) (2^k.2) X r
  have W : 0 < shiftWidth (logReference n) := by simp [shiftWidth]
  apply abs_mean_le W
  intro u _ v _
  let s := u+v
  let Apos (k : Cell) := ∑ g : Bool×Bool,
    sqrt (((2^k.1:ℕ):ℝ)*guardedEnergy n b (low.cols s k g))*
      positiveFactor (2^k.1) (2^k.2) X (low.rho s k g)
  let pos (k : Cell) := if 0.426*h ≤ (k.1:ℝ) then P k else Apos k
  have localBound (k : Cell) (hk : k ∈ K) :
      |nonemptyLow n A B s b terminal k chart| ≤ J*r*(D k+pos k+Q k) := by
    by_cases high : 0.426*h ≤ (k.1:ℝ)
    · have raw := D9NonemptyIdentitySplit.box_bound (s:=s) theta hn ha hab hb wide height bMin bMax large choices hk radius chart
      rw [show pos k=P k from ite_eq_left high]
      refine raw.trans_eq ?_
      unfold J comparisonFee D diagonalAt P Q eta X r
      ring
    · have lk : k ∈ L := mem_filter.mpr ⟨hk,high⟩
      have raw := D9NonemptyIdentitySplit.box_bound_on_support (s:=s) theta hn ha hab hb wide height bMin bMax large choices hk radius chart
        (low.rows s k) (low.cols s k) (low.rho s k) (low.rows_subset s k lk) (low.cols_subset s k lk)
        (low.inactive_row s k lk) (low.inactive_col s k lk)
        (fun g => (low.bounds s k lk g).1) (fun g => (low.bounds s k lk g).2) (low.harmonic s k lk)
      rw [show pos k=Apos k from ite_eq_right high]
      refine raw.trans_eq ?_
      unfold J comparisonFee D diagonalAt Q eta X r Apos
      ring
  have positiveSum : (∑ k∈K,pos k) = (∑ k∈H,P k)+(∑ k∈L,Apos k) := by
    rw [←sum_filter_add_sum_filter_not K (fun k => 0.426*h ≤ (k.1:ℝ)) pos]
    apply congrArg₂ (· + ·)
    · exact sum_congr rfl (fun _ hk => ite_eq_left (mem_filter.mp hk).2)
    · exact sum_congr rfl (fun _ hk => ite_eq_right (mem_filter.mp hk).2)
  have lowPay := low.paid s
  change |∑ k∈K,nonemptyLow n A B s b terminal k chart| ≤ _
  calc
    _ ≤ ∑ k∈K,|nonemptyLow n A B s b terminal k chart| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k∈K,J*r*(D k+pos k+Q k) := sum_le_sum localBound
    _ = J*r*(∑ k∈K,D k)+J*r*(∑ k∈H,P k)+J*r*(∑ k∈L,Apos k)+J*r*(∑ k∈K,Q k) := by
      rw [←mul_sum,sum_add_distrib,sum_add_distrib,positiveSum]
      ring
    _ ≤ diagonalCap*(r*V)+highCap*(r*V)+lowCap*(r*V)+inverseCap*(r*V) :=
      add_le_add (add_le_add (add_le_add diag hi) lowPay) inv
    _ = _ := by unfold radiusVolume r V; ring

#print axioms nonempty_on_ray_from_support_at

end
end OppermannP2.D9NonemptyAssembly
