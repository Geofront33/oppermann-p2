import OppermannP2.Analytic.HeadTail.HeadTailHighMarkRemainderAudit
import Batteries.Tactic.OpenPrivate

/-! The actual high-mark lane satisfies the global three dyadic bounds.
Its triangular average is therefore covered by a single all-ray bound. -/
namespace OppermannP2.HeadTailHighMarkWhole

open Real Finset TentTailCount
open ScoreSievePhysicalAxes ScoreSievePhysicalPackets ScoreSievePhysical ScoreSieveLevels
open ScoreSieveShiftedAssembly ScoreSieveDyadicBudget ScoreSieveWordMasks
open ScoreSieveScoreGeometry ScoreSievePhysicalFootprint ScoreSieveFirstLayer
open ScoreSieveShiftedMass (triangularMean shiftWidth)
open EulerScoreLaw (charge delta law charge_mono)
open LegendreP2.FullScore (Cell)
open HeadTailHighMarkSupport HeadTailHighMarkRemainder
open MonotoneHighMarkBoxAudit
open private level_geometry log_prod_bounds from OppermannP2.Analytic.ScoreSievePhysicalFootprint
open private mean_sum from OppermannP2.Analytic.HeadTail.PrefixAssemblyAudit

noncomputable section

private theorem dyadic_logs {n d p : ℕ} {terminal : ℕ → ℤ}
    (data : SieveData (reference n) terminal)
    (large : 3 ≤ cutoff n) (hit : (d,p) ∈ pairs n 0 terminal) :
    let L := logReference n
    let i := (p.log2:ℝ)*log 2
    let j := (d.log2:ℝ)*log 2
    i+j ≤ 0.55*L ∧ j ≤ 0.075*L ∧ 2*i+j ≤ 2*(14/29)*L := by
  intro L i j
  have hL : 1000 ≤ L := data.log_lower
  have lp : 0 < L := by linarith only [hL]
  obtain ⟨rowValid,mark,high,passes⟩ := pairs_read hL large hit
  have prime := (mem_markedPrimes.mp mark).1
  have level : ValidLevel (reference n) p (marked L p) := Or.inr ⟨mark,rfl⟩
  have ⟨_,_,_,grossCap,betaCap⟩ := level_geometry hL level
  unfold HeadTailHighMarkSupport.pass moduliAt capAt at passes
  simp only [ite_eq_right prime.ne_one,Nat.sub_zero] at passes
  let xs := primeWord d.primeFactors
  have word : xs ∈ acceptedWords (reference n) terminal (marked L p) (markChecked p) :=
    primeWord_mem passes
  have ordinary (q : ℕ) (hq : q ∈ xs) : q ∈ ordinarySet (reference n) :=
    List.mem_toFinset.mpr ((accepted_word_sublist word).subset hq)
  have lower (q : ℕ) (hq : q ∈ xs) : 3 ≤ q := (mem_ordinarySet.mp (ordinary q hq)).2.1
  have chosen := accepted_envelope hL level (by simp [markChecked])
    (fun q hq => (accepted_word_sublist word).subset hq) (fun q hq => data.choices q (ordinary q hq))
    ((accepted_word_descending word).imp (fun h => charge_mono h.le)) (mem_filter.mp word).2
  have total := scoreSum_le_budget
    (show 0 ≤ delta * (marked L p:ℝ) by positivity)
    (fun q hq => (log_nonneg (by exact_mod_cast (by decide : 1 ≤ 3).trans (lower q hq))).trans
      (charge_rounding (lower q hq)).1) chosen
  have xsProd : xs.prod = d := by
    have eq := List.prod_toFinset id (sort_nodup d.primeFactors (· ≥ ·))
    change (∏ q ∈ xs.toFinset, id q) = ((xs.map id).prod) at eq
    have prodEq : xs.prod = product d.primeFactors := by
      simpa only [xs,primeWord_toFinset,id_eq,List.map_id,product] using eq.symm
    exact prodEq.trans (Nat.prod_primeFactors_of_squarefree rowValid.2.1)
  have dLog := (log_prod_bounds lower).1.trans total
  rw [xsProd] at dLog
  have iLow : i ≤ log (p:ℝ) := by
    rw [show i = log ((2:ℝ)^p.log2) by dsimp [i]; rw [log_pow]]
    exact log_le_log (by positivity) (by exact_mod_cast (log2_box prime.pos).1)
  have jLow : j ≤ log (d:ℝ) := by
    rw [show j = log ((2:ℝ)^d.log2) by dsimp [j]; rw [log_pow]]
    exact log_le_log (by positivity) (by exact_mod_cast (log2_box rowValid.1).1)
  change 0.4459*L < log (p:ℝ) at high
  rw [show gross = (0.55:ℝ) by norm_num [gross]] at grossCap
  rw [show beta = (14/29:ℝ) by norm_num [beta]] at betaCap
  change log (p:ℝ) + delta*(marked L p:ℝ) ≤ 0.55*L at grossCap
  change 2*log (p:ℝ) + delta*(marked L p:ℝ) ≤ 2*(14/29:ℝ)*L at betaCap
  change log (d:ℝ) ≤ delta*(marked L p:ℝ) at dLog
  have jCap := jLow.trans dLog
  have shortCap : delta*(marked L p:ℝ) ≤ 0.075*L := by
    calc
      _ ≤ 2*(14/29:ℝ)*L - 2*log (p:ℝ) :=
        (le_sub_iff_add_le).mpr (by rw [add_comm]; exact betaCap)
      _ ≤ 2*(14/29:ℝ)*L - 2*(0.4459*L) :=
        sub_le_sub_left (mul_le_mul_of_nonneg_left high.le (by norm_num)) _
      _ ≤ _ := by
        rw [← mul_assoc, ← sub_mul]
        exact mul_le_mul_of_nonneg_right (by norm_num) lp.le
  exact ⟨(add_le_add iLow jCap).trans grossCap, jCap.trans shortCap,
    (add_le_add (mul_le_mul_of_nonneg_left iLow (by norm_num)) jCap).trans betaCap⟩

theorem boxes_geometry {n : ℕ} {terminal : ℕ → ℤ} {h : ℝ}
    (data : SieveData (reference n) terminal) (large : 3 ≤ cutoff n)
    (scale : logReference n = h*log 2) {k : Cell} (hit : k ∈ boxes n terminal) :
    (k.1:ℝ)+k.2 ≤ 0.55*h ∧ (k.2:ℝ) ≤ 0.075*h ∧ 2*(k.1:ℝ)+k.2 ≤ 2*(14/29)*h := by
  obtain ⟨⟨d,p⟩,mem,rfl⟩ := mem_image.mp hit
  have geom := dyadic_logs data large mem
  dsimp only [boxIndex] at *
  simp only [scale] at geom
  have l2 := log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨(mul_le_mul_iff_right₀ l2).mp ?_, (mul_le_mul_iff_right₀ l2).mp ?_,
    (mul_le_mul_iff_right₀ l2).mp ?_⟩
  · convert geom.1 using 1 <;> ring_nf
  · convert geom.2.1 using 1 <;> ring_nf
  · convert geom.2.2 using 1 <;> ring_nf

/-- The actual contribution of all high marked primes after taking the
shared shift average, on every window at log-height at least 1000. -/
theorem high_on_ray {n A B : ℕ} {terminal : ℕ → ℤ} {h : ℝ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (hn : 2 ≤ n)
    (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (data : SieveData (reference n) terminal) (large : 3 ≤ cutoff n)
    (scale : logReference n = h*log 2)
    (radius : 0.4851*(2:ℝ)^(h/2) ≤ (halfRadius (B-A):ℝ))
    {V0 : ℝ} (volume : 0.56/(0.124*(h*log 2)) ≤ V0) :
    |triangularMean (shiftWidth (logReference n)) (fun s => highContribution n A B s terminal)| ≤
      0.0005 * ((halfRadius (B-A):ℝ)*V0) := by
  let L := logReference n
  let W := shiftWidth L
  let T := boxes n terminal
  let F (k : Cell) (s : ℕ) :=
    scoreBox (B-A) A L (primeAxis n k.1) (ordinaryAxis n k.2)
      HeadTailHighMarkSupport.sign (rankAt terminal) s
  have hL : 1000 ≤ L := data.log_lower
  have lp : 0 < L := by linarith only [hL]
  have identity : (fun s => highContribution n A B s terminal) =
      (fun s => ∑ k∈T, F k s) := funext fun s =>
      high_contribution_eq_boxes hL large data.choices
  rw [identity,mean_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have primeMem (k : Cell) (p : ℕ) (hp : p ∈ primeAxis n k.1) :
      p ∈ markedPrimes L ∧ exp (0.4455*L) ≤ (p:ℝ) := by
    obtain ⟨_,mark,high⟩ := mem_filter.mp hp
    have prime := (mem_markedPrimes.mp mark).1
    refine ⟨mark,(le_log_iff_exp_le (Nat.cast_pos.mpr prime.pos)).mp ?_⟩
    change 0.4459*L < log (p:ℝ) at high
    linarith only [high,lp]
  have short (k : Cell) (d : ℕ) (hd : d ∈ ordinaryAxis n k.2) :
      2^k.2 ≤ d ∧ d < 2*2^k.2 ∧ Odd d := by
    obtain ⟨win,odd⟩ := mem_filter.mp ((mem_filter.mp hd).1)
    exact ⟨(mem_Ico.mp win).1,(mem_Ico.mp win).2,odd⟩
  have geo (k : Cell) (hk : k ∈ T) := boxes_geometry data large scale hk
  exact MonotoneHighMarkRayAudit.on_ray_at_1000 theta hn ha hab hb wide hL scale radius volume T
    (fun k => primeAxis n k.1) (fun k => ordinaryAxis n k.2) HeadTailHighMarkSupport.sign (rankAt terminal)
    (fun k _ p hp => (mem_filter.mp (mem_filter.mp hp).1).1)
    (fun k _ p hp => (mem_filter.mp (mem_filter.mp hp).1).2)
    (fun k _ d hd => short k d hd) (fun k _ p hp => primeMem k p hp)
    (fun _ _ d _ => by simp [HeadTailHighMarkSupport.sign])
    (fun k hk => (geo k hk).1) (fun k hk => (geo k hk).2.1) (fun k hk => (geo k hk).2.2)

#print axioms boxes_geometry
#print axioms high_on_ray

end
end OppermannP2.HeadTailHighMarkWhole
