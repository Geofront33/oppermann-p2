import OppermannP2.Analytic.AdaptivePairError
import OppermannP2.Analytic.AdaptivePairHarmonic

/-! The analytic first-D9 pair candidates. The archive proposes values.
The kernel checks every reciprocal mass, rounded harmonic error, and refund. -/

namespace OppermannP2.AdaptivePairCandidates

open Finset LegendreP2
open DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open HalfTable (scale halfTableVolume)
open HalfTable.Packed (read)
open AdaptivePairOrders (orders width)
open AdaptivePairHarmonic (box cut gap)
open AdaptiveWords (profileValue)
open private lines parseNat from OppermannP2.Analytic.AdaptiveTrace

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

structure Candidate where
  p : ℕ
  q : ℕ
  level : ℕ
  penalty16 : Bool
  harmonic : ℕ
  error : ℕ
  spatial : ℕ
  refund : ℕ
  deriving Inhabited

open Lean Elab Term in
elab "adaptivePairCandidates% " path:str : term => do
  let mut result := #[]
  for row in ← lines path.getString do
    let [p, q, cutoff, gap, harmonic, level, penalty, error, spatial, credit] := row |
      throwError "invalid analytic pair candidate"
    let p ← parseNat p
    let q ← parseNat q
    if (← parseNat cutoff) != cut p || (← parseNat gap) != AdaptivePairHarmonic.gap p q then
      throwError "wrong cut or gap in pair candidate"
    let penalty ← parseNat penalty
    if penalty != 0 && penalty != 16 then throwError "wrong pair candidate penalty"
    let args := #[mkRawNatLit p, mkRawNatLit q, mkRawNatLit (← parseNat level), toExpr (penalty == 16),
      mkRawNatLit (← parseNat harmonic), mkRawNatLit (← parseNat error),
      mkRawNatLit (← parseNat spatial), mkRawNatLit (← parseNat credit)]
    result := result.push (mkAppN (Lean.mkConst ``Candidate.mk) args)
  if result.size != 614 then throwError "expected 614 pair candidates"
  Meta.mkArrayLit (Lean.mkConst ``Candidate) result.toList

def candidates : Array Candidate :=
  adaptivePairCandidates% "data/first-d9-analytic-pairs.tsv"

def entry (i : ℕ) : Candidate := candidates[i]?.getD default

/-- Preserves only machine-readable equalities. The associated analytic
rectangle bound is supplied in the theorem below. -/
noncomputable def checked (c : Candidate) : Prop :=
  47 ≤ c.p ∧ c.p ≤ 61 ∧ c.p < c.q ∧ c.q ≤ 112 ∧ c.level < width ∧ c.error ≤ scale ∧
    c.harmonic = AdaptivePairHarmonic.word c.p c.q ∧
    c.error = read (AdaptivePairError.table c.penalty16 c.p) false c.level ⌈/⌉ 32 ∧
    c.refund = AdaptivePairWord.refundWord c.harmonic c.error c.spatial (gap c.p c.q)

private noncomputable instance (c : Candidate) : Decidable (checked c) := by
  unfold checked
  infer_instance

private theorem checkRange {start count i : ℕ}
    (all : ∀ t : Fin count, checked (entry (start+t.val)))
    (lo : start ≤ i) (hi : i < start+count) : checked (entry i) := by
  simpa only [Nat.add_sub_of_le lo] using all ⟨i-start, by omega⟩

private theorem checked000 : ∀ t : Fin 40, checked (entry (0+t.val)) := by decide +kernel
private theorem checked040 : ∀ t : Fin 40, checked (entry (40+t.val)) := by decide +kernel
private theorem checked080 : ∀ t : Fin 40, checked (entry (80+t.val)) := by decide +kernel
private theorem checked120 : ∀ t : Fin 40, checked (entry (120+t.val)) := by decide +kernel
private theorem checked160 : ∀ t : Fin 40, checked (entry (160+t.val)) := by decide +kernel
private theorem checked200 : ∀ t : Fin 40, checked (entry (200+t.val)) := by decide +kernel
private theorem checked240 : ∀ t : Fin 40, checked (entry (240+t.val)) := by decide +kernel
private theorem checked280 : ∀ t : Fin 40, checked (entry (280+t.val)) := by decide +kernel
private theorem checked320 : ∀ t : Fin 40, checked (entry (320+t.val)) := by decide +kernel
private theorem checked360 : ∀ t : Fin 40, checked (entry (360+t.val)) := by decide +kernel
private theorem checked400 : ∀ t : Fin 40, checked (entry (400+t.val)) := by decide +kernel
private theorem checked440 : ∀ t : Fin 40, checked (entry (440+t.val)) := by decide +kernel
private theorem checked480 : ∀ t : Fin 40, checked (entry (480+t.val)) := by decide +kernel
private theorem checked520 : ∀ t : Fin 40, checked (entry (520+t.val)) := by decide +kernel
private theorem checked560 : ∀ t : Fin 40, checked (entry (560+t.val)) := by decide +kernel
private theorem checked600 : ∀ t : Fin 14, checked (entry (600+t.val)) := by decide +kernel

theorem all_checked {i : ℕ} (fit : i < 614) : checked (entry i) := by
  by_cases h : i < 320
  · by_cases h : i < 160
    · by_cases h : i < 80
      · by_cases h : i < 40
        · exact checkRange checked000 (by omega) (by omega)
        · exact checkRange checked040 (by omega) (by omega)
      · by_cases h : i < 120
        · exact checkRange checked080 (by omega) (by omega)
        · exact checkRange checked120 (by omega) (by omega)
    · by_cases h : i < 240
      · by_cases h : i < 200
        · exact checkRange checked160 (by omega) (by omega)
        · exact checkRange checked200 (by omega) (by omega)
      · by_cases h : i < 280
        · exact checkRange checked240 (by omega) (by omega)
        · exact checkRange checked280 (by omega) (by omega)
  · by_cases h : i < 480
    · by_cases h : i < 400
      · by_cases h : i < 360
        · exact checkRange checked320 (by omega) (by omega)
        · exact checkRange checked360 (by omega) (by omega)
      · by_cases h : i < 440
        · exact checkRange checked400 (by omega) (by omega)
        · exact checkRange checked440 (by omega) (by omega)
    · by_cases h : i < 560
      · by_cases h : i < 520
        · exact checkRange checked480 (by omega) (by omega)
        · exact checkRange checked520 (by omega) (by omega)
      · by_cases h : i < 600
        · exact checkRange checked560 (by omega) (by omega)
        · exact checkRange checked600 (by omega) (by omega)

noncomputable def rectangle (n A : ℕ) (c : Candidate) : ℝ :=
  halfTentRectangle n A ((box c.p c.q).image (fun r => (r.1*r.2:ℕ)))
    (AdaptiveWindow.moduli (AdaptiveReplay.rows (orders c.penalty16) (cut c.p) false c.level))
    (fun _ => 1) AdaptiveWindow.sign

theorem candidate_sound (theta : Theta4) (root : ThetaRoot) {n A i : ℕ} (fit : i < 614)
    (spatial : |rectangle n A (entry i)| ≤ profileValue (entry i).spatial * halfTableVolume n 190) :
    let c := entry i
    (c.refund:ℝ)*955*halfTableVolume n 190 ≤ (scale:ℝ) *
      ∑ r ∈ FineD9.ledgerPairs 190 1957 955 with FineD9.primePairBit r = (c.p,c.q),
        SieveMass.pairRefundMass n A 1957 955 r := by
  dsimp only
  let c := entry i
  obtain ⟨lo, hi, pq, qmax, lane, efit, harmonic, err, eq⟩ : checked c := all_checked fit
  have h : cut c.p + cut c.q ≤ 1002 := by unfold cut; omega
  have coef := AdaptivePairError.lower_harmonic root c.penalty16 lo hi lane
  rw [← err] at coef
  have sound := AdaptivePairWord.credit_of_bounds (n := n) (A := A)
    (h := c.harmonic) (s := c.spatial) (box c.p c.q)
    (AdaptivePairHarmonic.ordered lo pq) (AdaptivePairHarmonic.before_cut lo)
    (AdaptivePairHarmonic.gap_le lo pq h)
    (AdaptivePairError.brackets root c.penalty16 lo hi) coef efit
    (by rw [harmonic]; exact AdaptivePairHarmonic.word_sound theta root lo pq) spatial
  rw [← eq] at sound
  exact sound.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (AdaptivePairHarmonic.subset_ledger lo pq qmax)
    (fun r _ _ => mul_nonneg (le_max_left _ _) (SieveMass.cofactorMass_nonneg ..)))
    (Nat.cast_nonneg _))

#print axioms all_checked
#print axioms candidate_sound

end OppermannP2.AdaptivePairCandidates
