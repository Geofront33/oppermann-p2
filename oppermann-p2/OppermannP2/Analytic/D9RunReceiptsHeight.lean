import OppermannP2.Analytic.D9RunPricingHeight
import OppermannP2.Analytic.D9RunRows
import OppermannP2.Analytic.D9CoarseMarkedHeight

/-! Carry an already checked run ledger to a larger height. Only one
outward multiplication per marked bit is used at the new height. -/

namespace OppermannP2.D9CoarseProfile

open Finset Real BrunBudget D9Terminal
open BrunMarkedAdapter (sieveSign sieveSign_abs_le)
open HighMarkedRosser (upperModuli weight)
open HalfTable (halfTableVolume)
open D9TerminalFirst (primeDensityWord)
open LegendreP2.DyadicBlockMachine.PriceWords (supportWord)
open LegendreP2.DyadicPrimeMass (Theta4)
open private sum_run_reverse from OppermannP2.Analytic.D9RunReceipts
open private D9Terminal.modulus_box D9Terminal.prime_box D9Terminal.prime_count D9Terminal.prime_mem
  D9Terminal.unitWeight D9Terminal.unitWeight_abs from OppermannP2.Analytic.D9TerminalSpatial

theorem RunReceipt.sound_height {s : RunReceipt} {entries : Array PowerEntry} (registry : checkPowerRegistry entries=true)
    (lookup : ℤ→ℕ) (profile : ℕ→ℕ→ℕ) {anchor : Anchor} {i L H j n A : ℕ}
    (verified : s.checked entries lookup profile i (4*L) j) (theta : Theta4) (wide : 160 ≤ anchor.cutoff)
    (hi : i∈anchor.bits) (hn : 1999 ≤ n) (side : A=n^2 ∨ A=n*(n+1))
    (later : L≤H) (height : (2:ℕ)^(4*H) ≤ (n^2+2*n)^4)
    (densities : ∀ r∈Ico s.start s.stop, ((moduliInBit anchor j r).card:ℝ) ≤
      value (supportWord profile ((j+3)/4) j r)*(2:ℝ)^r) :
    (∑ r∈Ico s.start s.stop, |halfTentRectangle n A (moduliInBit anchor j r)
      (primesInBit anchor i) sieveSign (D9Terminal.unitWeight anchor i)|/sqrt ((n:ℝ)^2+2*n)) ≤ heightDecay (4*L) (4*H)*value s.debit := by
  obtain ⟨positive,_,same,fitted,wordCheck,runCheck⟩ := verified
  let m := s.method entries lookup i (4*L)
  have valid : m.valid i s.last (4*L) := Method.valid_with_registry registry lookup (Method.legalShape_valid ..)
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
  refine (m.run_sound_height valid fitted hn side later height (by unfold RunReceipt.last RunReceipt.stop; omega)
    (primesInBit anchor i) (fun k => moduliInBit anchor j (s.last-k)) (D9Terminal.unitWeight anchor i) sieveSign
    (D9Terminal.prime_box wide hi) (fun _ _ => D9Terminal.modulus_box _)
    (fun _ hp => (D9Terminal.prime_mem wide hi hp).1) (fun _ hp => D9Terminal.unitWeight_abs wide hi hp)
    (fun _ _ _ _ => sieveSign_abs_le _) (rho:=primeDensityWord i) (tau:=s.density profile j) ?_ localDensity).trans ?_
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using D9Terminal.prime_count theta wide hi
  · exact mul_le_mul_of_nonneg_left (Method.run_quote_sound positive fitted wordCheck runCheck) (heightDecay_pos ..).le

theorem RunReceipt.checkedRow_sound_height {entries : Array PowerEntry} (registry : checkPowerRegistry entries=true)
    (lookup : ℤ→ℕ) (profile : ℕ→ℕ→ℕ) {anchor : Anchor} {i j n A H : ℕ}
    {receipts : List RunReceipt} {first : ℕ}
    (check : checkedRow entries lookup profile i (4*anchor.height) j receipts first)
    (theta : Theta4) (wide : 160≤anchor.cutoff) (hi : i∈anchor.bits) (hn : 1999≤n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : anchor.height≤H) (height : (2:ℕ)^(4*H)≤(n^2+2*n)^4)
    (densities : ∀ r<lastBit j+1, ((moduliInBit anchor j r).card:ℝ) ≤
      value (supportWord profile ((j+3)/4) j r)*(2:ℝ)^r) :
    (∑ r∈Ico first (lastBit j+1), |halfTentRectangle n A (moduliInBit anchor j r)
      (primesInBit anchor i) sieveSign (D9Terminal.unitWeight anchor i)|/sqrt ((n:ℝ)^2+2*n)) ≤
        heightDecay (4*anchor.height) (4*H)*value (receipts.map RunReceipt.debit).sum := by
  let loss (r : ℕ) := |halfTentRectangle n A (moduliInBit anchor j r)
    (primesInBit anchor i) sieveSign (D9Terminal.unitWeight anchor i)|/sqrt ((n:ℝ)^2+2*n)
  change (∑ r∈Ico first (lastBit j+1),loss r) ≤ _
  induction receipts generalizing first with
  | nil =>
    have eq : first=lastBit j+1 := check
    simp [eq,value]
  | cons head tail ih =>
    obtain ⟨aligned,valid,rest⟩ := check
    have cap : head.stop≤lastBit j+1 := valid.2.1
    have left := RunReceipt.sound_height registry lookup profile valid theta wide hi hn side later height
      (fun r hr => densities r ((mem_Ico.mp hr).2.trans_le cap))
    change (∑ r∈Ico head.start head.stop,loss r) ≤ heightDecay (4*anchor.height) (4*H)*value head.debit at left
    have right := ih rest
    have leStop : head.start≤head.stop := Nat.le_add_right _ _
    rw [←aligned,←sum_Ico_consecutive loss leStop cap]
    exact (add_le_add left right).trans_eq (by simp [value,add_div,mul_add])

theorem RunReceipt.spatialWord_sound_height {entries : Array PowerEntry} (registry : checkPowerRegistry entries=true)
    (lookup : ℤ→ℕ) (profile : ℕ→ℕ→ℕ) {anchor : Anchor} {i j n A H : ℕ} {receipts : List RunReceipt}
    (check : checkedRow entries lookup profile i (4*anchor.height) j receipts 0)
    (theta : Theta4) (wide : 160≤anchor.cutoff) (hi : i∈anchor.bits) (validLevel : 9≤j)
    (hn : 1999≤n) (side : A=n^2 ∨ A=n*(n+1)) (later : anchor.height≤H) (height : (2:ℕ)^(4*H)≤(n^2+2*n)^4)
    (densities : ∀ r<lastBit j+1, ((moduliInBit anchor j r).card:ℝ) ≤
      value (supportWord profile ((j+3)/4) j r)*(2:ℝ)^r) :
    |halfTentRectangle n A (upperModuli anchor.cutoff j) (primesInBit anchor i) sieveSign (weight anchor.mark)| ≤
      value (productWord (heightWord (H-anchor.height)) (spatialWord anchor i receipts))*halfTableVolume n anchor.cutoff := by
  have interval : Icc 0 (lastBit j)=Ico 0 (lastBit j+1) := by
    ext r
    simp only [mem_Icc,mem_Ico]
    omega
  have total := checkedRow_sound_height registry lookup profile check theta wide hi hn side later height densities
  rw [←interval] at total
  refine (marked_sound_of_real_total theta wide hn hi validLevel total).trans ?_
  apply mul_le_mul_of_nonneg_right _ (D9Terminal.volume_nonneg anchor n)
  let g := heightDecay (4*anchor.height) (4*H)
  let debit := (receipts.map RunReceipt.debit).sum
  let mark := value (markWord anchor i)
  let norm := value (normalizationWord anchor)
  have nn (w : ℕ) : 0≤value w := by unfold value; positivity
  have anchored : mark*(norm*value debit)≤value (spatialWord anchor i receipts) :=
    (mul_le_mul_of_nonneg_left (productWord_sound _ _) (nn _)).trans (productWord_sound _ _)
  calc
    _ = g*(mark*(norm*value debit)) := by change mark*(norm*(g*value debit))=_; ring
    _ ≤ g*value (spatialWord anchor i receipts) :=
      mul_le_mul_of_nonneg_left anchored (heightDecay_pos ..).le
    _ ≤ value (heightWord (H-anchor.height))*value (spatialWord anchor i receipts) :=
      mul_le_mul_of_nonneg_right (heightWord_sound later) (nn _)
    _ ≤ _ := productWord_sound _ _

#print axioms RunReceipt.sound_height
#print axioms RunReceipt.spatialWord_sound_height

end OppermannP2.D9CoarseProfile
