import OppermannP2.Analytic.D9RunDualReceipts
import OppermannP2.Analytic.D9RunDualQuarterPricing
import OppermannP2.Analytic.D9DualQuarterEnvelope

/-! Sum the fast shares on the same checked support used by the ordinary
D9 ledger, then round out only once per marked bit and power. -/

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

theorem RunReceipt.sound_dual_quarter {s : RunReceipt} {entries : Array PowerEntry} (registry : checkPowerRegistry entries=true)
    (lookup price : ℤ→ℕ) (priced : ∀ m,price m=registryWord entries lookup m)
    (profile : ℕ→ℕ→ℕ) {anchor : Anchor} {i L a j n A : ℕ}
    (verified : s.checked entries lookup profile i (4*L) j) (theta : Theta4) (wide : 160 ≤ anchor.cutoff)
    (hi : i∈anchor.bits) (hn : 1999 ≤ n) (side : A=n^2 ∨ A=n*(n+1))
    (later : 4*L ≤ a) (height : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (densities : ∀ r∈Ico s.start s.stop, ((moduliInBit anchor j r).card:ℝ) ≤ 
      value (supportWord profile ((j+3)/4) j r)*(2:ℝ)^r) :
    (∑ r∈Ico s.start s.stop, |halfTentRectangle n A (moduliInBit anchor j r)
      (primesInBit anchor i) sieveSign (D9Terminal.unitWeight anchor i)|/sqrt ((n:ℝ)^2+2*n)) ≤ 
        quarterSlow L a*(value s.debit-value (s.fastWord price i (4*L)))+
          quarterFast L a*value (s.fastWord price i (4*L)) := by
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
  have fast_eq : s.fastWord price i (4*L)=m.runFastWord s.roots := by
    unfold RunReceipt.fastWord m RunReceipt.method
    rw [Method.withPrice_eq priced]
  rw [sum_run_reverse,fast_eq]
  refine (m.run_sound_dual_quarter valid fitted hn side later height (by unfold RunReceipt.last RunReceipt.stop; omega)
    positive (primesInBit anchor i) (fun k => moduliInBit anchor j (s.last-k))
    (D9Terminal.unitWeight anchor i) sieveSign (D9Terminal.prime_box wide hi) (fun _ _ => D9Terminal.modulus_box _)
    (fun _ hp => (D9Terminal.prime_mem wide hi hp).1) (fun _ hp => D9Terminal.unitWeight_abs wide hi hp)
    (fun _ _ _ _ => sieveSign_abs_le _) (rho:=primeDensityWord i) (tau:=s.density profile j) ?_ localDensity
    wordCheck runCheck).2
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using D9Terminal.prime_count theta wide hi

theorem RunReceipt.checkedRow_sound_dual_quarter {entries : Array PowerEntry} (registry : checkPowerRegistry entries=true)
    (lookup price : ℤ→ℕ) (priced : ∀ m,price m=registryWord entries lookup m)
    (profile : ℕ→ℕ→ℕ) {anchor : Anchor} {i j n A a : ℕ}
    {receipts : List RunReceipt} {first : ℕ}
    (check : checkedRow entries lookup profile i (4*anchor.height) j receipts first)
    (theta : Theta4) (wide : 160 ≤ anchor.cutoff) (hi : i∈anchor.bits) (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 4*anchor.height ≤ a) (height : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (densities : ∀ r<lastBit j+1, ((moduliInBit anchor j r).card:ℝ) ≤ 
      value (supportWord profile ((j+3)/4) j r)*(2:ℝ)^r) :
    (∑ r∈Ico first (lastBit j+1), |halfTentRectangle n A (moduliInBit anchor j r)
      (primesInBit anchor i) sieveSign (D9Terminal.unitWeight anchor i)|/sqrt ((n:ℝ)^2+2*n)) ≤ 
        quarterSlow anchor.height a*(value (receipts.map RunReceipt.debit).sum-
          value (fastDebit price i (4*anchor.height) receipts))+
        quarterFast anchor.height a*value (fastDebit price i (4*anchor.height) receipts) := by
  let loss (r : ℕ) := |halfTentRectangle n A (moduliInBit anchor j r) (primesInBit anchor i)
    sieveSign (D9Terminal.unitWeight anchor i)|/sqrt ((n:ℝ)^2+2*n)
  change (∑ r∈Ico first (lastBit j+1),loss r) ≤ _
  induction receipts generalizing first with
  | nil =>
    have eq : first=lastBit j+1 := check
    simp [eq,fastDebit,value]
  | cons head tail ih =>
    obtain ⟨aligned,valid,rest⟩ := check
    have cap : head.stop ≤ lastBit j+1 := valid.2.1
    have left := RunReceipt.sound_dual_quarter registry lookup price priced profile valid theta wide hi hn side later height
      (fun r hr => densities r ((mem_Ico.mp hr).2.trans_le cap))
    change (∑ r∈Ico head.start head.stop,loss r) ≤ _ at left
    have right := ih rest
    have leStop : head.start ≤ head.stop := Nat.le_add_right _ _
    rw [←aligned,←sum_Ico_consecutive loss leStop cap]
    exact (add_le_add left right).trans_eq (by simp [fastDebit,value,add_div]; ring)

theorem RunReceipt.spatialWord_sound_dual_quarter {entries : Array PowerEntry} (registry : checkPowerRegistry entries=true)
    (lookup price : ℤ→ℕ) (priced : ∀ m,price m=registryWord entries lookup m)
    (profile : ℕ→ℕ→ℕ) {anchor : Anchor} {i j n A a : ℕ} {receipts : List RunReceipt}
    (check : checkedRow entries lookup profile i (4*anchor.height) j receipts 0)
    (theta : Theta4) (wide : 160 ≤ anchor.cutoff) (hi : i∈anchor.bits) (validLevel : 9 ≤ j)
    (hn : 1999 ≤ n) (side : A=n^2 ∨ A=n*(n+1)) (later : 4*anchor.height ≤ a)
    (height : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (densities : ∀ r<lastBit j+1, ((moduliInBit anchor j r).card:ℝ) ≤ 
      value (supportWord profile ((j+3)/4) j r)*(2:ℝ)^r) :
    |halfTentRectangle n A (upperModuli anchor.cutoff j) (primesInBit anchor i) sieveSign (weight anchor.mark)| ≤ 
      value (quarterSpatialWord (a-4*anchor.height)
        (spatialWord anchor i receipts-fastSpatialWord price anchor i receipts)
        (fastSpatialWord price anchor i receipts))*halfTableVolume n anchor.cutoff := by
  have interval : Icc 0 (lastBit j)=Ico 0 (lastBit j+1) := by
    ext r
    simp only [mem_Icc,mem_Ico]
    omega
  have total := checkedRow_sound_dual_quarter registry lookup price priced profile check theta wide hi hn side later height densities
  rw [←interval] at total
  refine (marked_sound_of_real_total theta wide hn hi validLevel total).trans ?_
  apply mul_le_mul_of_nonneg_right _ (D9Terminal.volume_nonneg anchor n)
  let s := quarterSlow anchor.height a
  let f := quarterFast anchor.height a
  let d := a-4*anchor.height
  let debit := value (receipts.map RunReceipt.debit).sum
  let paid := value (fastDebit price i (4*anchor.height) receipts)
  let mark := value (markWord anchor i)
  let norm := value (normalizationWord anchor)
  let B := spatialWord anchor i receipts
  let F := fastSpatialWord price anchor i receipts
  have nn (w : ℕ) : 0 ≤ value w := by unfold value; positivity
  have sn : 0 ≤ s := (binaryPower_pos _).le
  have order : f ≤ s := (height_component_factors (show (0:ℝ) ≤ (d:ℝ)/4 by positivity)).1
  have anchored : mark*(norm*debit) ≤ value B :=
    (mul_le_mul_of_nonneg_left (productWord_sound _ _) (nn _)).trans (productWord_sound _ _)
  have part : value F ≤ mark*(norm*paid) := fastSpatialWord_lower price anchor i receipts
  have live : F ≤ B := fastSpatialWord_le price anchor i receipts
  have sub : value B-value F=value (B-F) := by unfold value; rw [Nat.cast_sub live,sub_div]
  have dual := dual_decay_of_bounds sn order anchored part
  rw [sub] at dual
  obtain ⟨q,r⟩ := dual_quarter_power_bounds d
  have slow_bound : s ≤ quarterSlowRatio^d := by
    change binaryPower (-3*((d:ℝ)/4)/8) ≤ _
    rw [show -3*((d:ℝ)/4)/8 = -3*(d:ℝ)/32 by ring]
    exact q
  have fast_bound : f ≤ quarterFastRatio^d := by
    change binaryPower (-5*((d:ℝ)/4)/8) ≤ _
    rw [show -5*((d:ℝ)/4)/8 = -5*(d:ℝ)/32 by ring]
    exact r
  have rounded := (quarterSpatialWord_bounds d (B-F) F).1
  have roundValue : quarterSlowRatio^d*value (B-F)+quarterFastRatio^d*value F ≤ value (quarterSpatialWord d (B-F) F) := by
    unfold value
    rw [←mul_div_assoc,←mul_div_assoc,←add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa only [mul_comm] using rounded
  calc
    _ = s*(mark*(norm*debit)-mark*(norm*paid))+f*(mark*(norm*paid)) := by
      change mark*(norm*(s*(debit-paid)+f*paid)) = _
      ring
    _ ≤ s*value (B-F)+f*value F := dual
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_right slow_bound (nn _))
      (mul_le_mul_of_nonneg_right fast_bound (nn _))).trans roundValue

#print axioms RunReceipt.spatialWord_sound_dual_quarter

end OppermannP2.D9CoarseProfile
