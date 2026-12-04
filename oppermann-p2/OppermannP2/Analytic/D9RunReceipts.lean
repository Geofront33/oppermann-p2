import OppermannP2.Analytic.D9RunWordCheck
import OppermannP2.Analytic.D9RunMarked
import OppermannP2.Analytic.D9CoarseConstructed

/-! Check a directed run and its density proof against a common profile. -/

namespace OppermannP2.D9CoarseProfile

open Finset Real BrunBudget D9Terminal
open BrunMarkedAdapter (sieveSign sieveSign_abs_le)
open D9TerminalFirst (primeDensityWord)
open LegendreP2.DyadicBlockMachine.PriceWords (supportWord squarefreeWord rational)
open LegendreP2.DyadicPrimeMass (Theta4)
open private D9Terminal.modulus_box D9Terminal.prime_box D9Terminal.prime_count D9Terminal.prime_mem
  D9Terminal.unitWeight D9Terminal.unitWeight_abs from OppermannP2.Analytic.D9TerminalSpatial

structure RunReceipt where
  start : ℕ
  count : ℕ
  mode : ℕ
  shift : ℕ
  quote : ℕ
  debit : ℕ
  roots : RootBounds

def RunReceipt.stop (s : RunReceipt) : ℕ := s.start+s.count
def RunReceipt.last (s : RunReceipt) : ℕ := s.stop-1

private def zeroPowers : Powers := ⟨0,0,0,0⟩

def RunReceipt.shape (s : RunReceipt) : Method :=
  match s.mode with
  | 0 => .direct 0 0
  | 1 => .d6 false zeroPowers
  | 2 => .d6 true zeroPowers
  | 3 => .ordinary s.shift zeroPowers
  | 4 => .prime s.shift zeroPowers 0
  | _ => .early

def RunReceipt.method (s : RunReceipt) (entries : Array PowerEntry) (lookup : ℤ→ℕ) (i a : ℕ) : Method :=
  (s.shape.legalShape i s.last a).withRegistry entries lookup i s.last a

def RunReceipt.density (s : RunReceipt) (profile : ℕ→ℕ→ℕ) (j : ℕ) : ℕ :=
  if s.mode=5 then unit else supportWord profile ((j+3)/4) j s.last

def RunReceipt.sameDensity (s : RunReceipt) (j : ℕ) : Prop :=
  s.mode=5 ∨ s.count=1 ∨ (s.last+15<(j+3)/4 ∧ (15 ≤ s.start ∨ s.last<15))

private theorem supportWord_le_unit (profile : ℕ→ℕ→ℕ) (q j r : ℕ) :
    supportWord profile q j r ≤ unit := by
  have free : squarefreeWord r ≤ unit := by
    by_cases large : 15 ≤ r
    · simpa [squarefreeWord,LegendreP2.DyadicAxisDensity.squarefreePPM,large] using
        (by decide : rational 623000 1000000 ≤ unit)
    · simpa [squarefreeWord,LegendreP2.DyadicAxisDensity.squarefreePPM,large] using
        (by decide : rational 1000000 1000000 ≤ unit)
  unfold supportWord
  split
  · exact (min_le_left ..).trans free
  · exact free

theorem RunReceipt.density_le {s : RunReceipt} {j r : ℕ} (profile : ℕ→ℕ→ℕ)
    (same : s.sameDensity j) (inRun : r∈Ico s.start s.stop) :
    supportWord profile ((j+3)/4) j r ≤ s.density profile j := by
  by_cases early : s.mode=5
  · simpa [RunReceipt.density,early] using supportWord_le_unit profile ((j+3)/4) j r
  have ⟨lo,hi⟩ := mem_Ico.mp inRun
  have upper : r ≤ s.last := by simp only [RunReceipt.last]; omega
  simp only [RunReceipt.density,ite_eq_right early]
  rcases same with impossible | single | ⟨tail, middle | small⟩
  · contradiction
  · have exactLast : r=s.last := by
      unfold RunReceipt.stop at hi
      unfold RunReceipt.last RunReceipt.stop
      omega
    rw [exactLast]
  · rw [supportWord_middle profile (middle.trans lo) (by omega),
        supportWord_middle profile (middle.trans (lo.trans upper)) tail]
  · have noTail : ¬(j+3)/4-r ≤ 15 := by omega
    have noTailLast : ¬(j+3)/4-s.last ≤ 15 := by omega
    have little : ¬15 ≤ r := by omega
    have littleLast : ¬15 ≤ s.last := by omega
    simp [supportWord,noTail,noTailLast,squarefreeWord,LegendreP2.DyadicAxisDensity.squarefreePPM,little,littleLast]

def RunReceipt.checked (s : RunReceipt) (entries : Array PowerEntry) (lookup : ℤ→ℕ)
    (profile : ℕ→ℕ→ℕ) (i a j : ℕ) : Prop :=
  let m := s.method entries lookup i a
  0<s.count ∧ s.stop ≤ lastBit j+1 ∧ s.sameDensity j ∧ m.shiftFits s.last s.count ∧
    m.wordCheck (s.density profile j) (primeDensityWord i) s.quote s.roots ∧
      m.debitCheck s.last s.count s.quote s.debit

instance (s : RunReceipt) (entries : Array PowerEntry) (lookup : ℤ→ℕ) (profile : ℕ→ℕ→ℕ) (i a j : ℕ) :
    Decidable (s.checked entries lookup profile i a j) := by
  have fits (m : Method) : Decidable (m.shiftFits s.last s.count) := by
    cases m <;> unfold Method.shiftFits <;> infer_instance
  unfold RunReceipt.checked RunReceipt.sameDensity
  infer_instance

private theorem sum_run_reverse (f : ℕ→ℝ) (s : RunReceipt) :
    (∑ r∈Ico s.start s.stop, f r)=∑ k∈range s.count, f (s.last-k) := by
  rw [sum_Ico_eq_sum_range, show s.stop-s.start=s.count by simp [RunReceipt.stop]]
  rw [←sum_range_reflect (fun k => f (s.start+k)) s.count]
  apply sum_congr rfl
  intro k hk
  congr 1
  have live := mem_range.mp hk
  simp only [RunReceipt.last,RunReceipt.stop]
  omega

theorem RunReceipt.sound {s : RunReceipt} {entries : Array PowerEntry} (registry : checkPowerRegistry entries=true)
    (lookup : ℤ→ℕ) (profile : ℕ→ℕ→ℕ) {anchor : Anchor} {i a j n A : ℕ}
    (verified : s.checked entries lookup profile i a j) (theta : Theta4) (wide : 160 ≤ anchor.cutoff)
    (hi : i∈anchor.bits) (hn : 1999 ≤ n) (side : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (densities : ∀ r∈Ico s.start s.stop, ((moduliInBit anchor j r).card:ℝ) ≤
      value (supportWord profile ((j+3)/4) j r)*(2:ℝ)^r) :
    (∑ r∈Ico s.start s.stop, |halfTentRectangle n A (moduliInBit anchor j r)
      (primesInBit anchor i) sieveSign (D9Terminal.unitWeight anchor i)|/sqrt ((n:ℝ)^2+2*n)) ≤ value s.debit := by
  obtain ⟨positive,_,same,fitted,wordCheck,runCheck⟩ := verified
  let m := s.method entries lookup i a
  have valid : m.valid i s.last a := Method.valid_with_registry registry lookup (Method.legalShape_valid ..)
  have inside (k : ℕ) (hk : k<s.count) : s.last-k∈Ico s.start s.stop := by
    apply mem_Ico.mpr
    unfold RunReceipt.last RunReceipt.stop
    omega
  have localDensity (k : ℕ) (hk : k<s.count) : ((moduliInBit anchor j (s.last-k)).card:ℝ) ≤
      value (s.density profile j)*(2:ℝ)^(s.last-k) := by
    apply (densities _ (inside k hk)).trans
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (s.density_le profile same (inside k hk))) (by positivity))
      (by positivity)
  rw [sum_run_reverse]
  refine (m.run_sound valid fitted hn side height (by unfold RunReceipt.last RunReceipt.stop; omega)
    (primesInBit anchor i) (fun k => moduliInBit anchor j (s.last-k)) (D9Terminal.unitWeight anchor i) sieveSign
    (D9Terminal.prime_box wide hi) (fun _ _ => D9Terminal.modulus_box _)
    (fun _ hp => (D9Terminal.prime_mem wide hi hp).1) (fun _ hp => D9Terminal.unitWeight_abs wide hi hp)
    (fun _ _ _ _ => sieveSign_abs_le _) (rho:=primeDensityWord i) (tau:=s.density profile j) ?_ localDensity).trans ?_
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using D9Terminal.prime_count theta wide hi
  · exact Method.run_quote_sound positive fitted wordCheck runCheck

#print axioms RunReceipt.sound

end OppermannP2.D9CoarseProfile
