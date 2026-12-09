import PureMarkSupport1398
import PureMarkPhysical1398
import PureMarkRay1398

/-! The actual large marked prime contribution at the lowered seam. -/
namespace OppermannP2.PureMarkWindow1398

open Real Finset TentTailCount
open ScoreSievePhysicalAxes ScoreSievePhysicalPackets ScoreSievePhysical ScoreSieveLevels
open ScoreSieveShiftedAssembly ScoreSieveDyadicBudget ScoreSieveWordMasks
open ScoreSieveScoreGeometry ScoreSievePhysicalFootprint ScoreSieveFirstLayer
open ScoreSieveShiftedMass (triangularMean shiftWidth mean_const mean_mono)
open EulerScoreLaw (charge delta law charge_mono)
open LegendreP2.FullScore (Cell)
open HeadTailHighMarkSupport (High pairs)
open HeadTailHighMarkRemainder (boxes primeAxis ordinaryAxis rankAt highContribution boxIndex)
open MonotoneHighMarkBoxAudit (scoreBox highPrimeEta)
open PrefixPureRay PrefixCrossedConstantsAudit
open PureMarkBox1398 (pureDiagonal pureNonzero)
open PureMarkSupport1398 (pairs_read high_contribution_eq_boxes)
open ScoreSievePhysicalSupport (prefix_budget)
open private log_prod_bounds from OppermannP2.Analytic.ScoreSievePhysicalFootprint
open private mean_sum from OppermannP2.Analytic.HeadTail.PrefixAssemblyAudit
open private M dyad from OppermannP2.Analytic.HeadTail.PrefixPureGeometryAudit

noncomputable section
open scoped Classical

private theorem marked_caps {n p : ℕ} (lp : 0 < logReference n)
    (mark : p ∈ markedPrimes (logReference n)) :
    log (p:ℝ)+delta*(marked (logReference n) p:ℝ) ≤ 0.55*logReference n ∧
    2*log (p:ℝ)+delta*(marked (logReference n) p:ℝ) ≤ 2*(14/29:ℝ)*logReference n := by
  have p0 : 0 < (p:ℝ) := by exact_mod_cast (mem_markedPrimes.mp mark).1.pos
  have top := log_le_log p0 (mem_markedPrimes.mp mark).2.2.le
  rw [log_exp] at top
  have ratio : log (p:ℝ)/logReference n ≤ 125/263 := (div_le_iff₀ lp).mpr top
  have ex0 : 0 ≤ markedExponent (log (p:ℝ)/logReference n) := by
    unfold markedExponent
    norm_num [ScoreSieveMarked.grossHeight,ScoreSieveMarked.spatialHeight]
    exact ⟨by linarith only [ratio], by linarith only [ratio]⟩
  have lev := (level_bounds (mul_nonneg ex0 lp.le)).2
  change (marked (logReference n) p:ℝ)*delta ≤ _ at lev
  have gross := mul_le_mul_of_nonneg_right
    (min_le_left ((11/20:ℝ)-log (p:ℝ)/logReference n)
      (2*((14/29:ℝ)-log (p:ℝ)/logReference n))) lp.le
  have beta := mul_le_mul_of_nonneg_right
    (min_le_right ((11/20:ℝ)-log (p:ℝ)/logReference n)
      (2*((14/29:ℝ)-log (p:ℝ)/logReference n))) lp.le
  change markedExponent (log (p:ℝ)/logReference n)*logReference n ≤ _ at gross beta
  rw [sub_mul,div_mul_cancel₀ _ lp.ne'] at gross
  rw [mul_assoc,sub_mul,div_mul_cancel₀ _ lp.ne'] at beta
  exact ⟨by linarith only [lev.trans gross,mul_comm delta (marked (logReference n) p:ℝ)],
    by linarith only [lev.trans beta,mul_comm delta (marked (logReference n) p:ℝ)]⟩

private theorem dyadic_logs {n d p : ℕ} {terminal : ℕ → ℤ}
    (height : 1 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (hit : (d,p) ∈ pairs n 0 terminal) :
    let L := logReference n
    let i := (p.log2:ℝ)*log 2
    let j := (d.log2:ℝ)*log 2
    i+j ≤ 0.55*L ∧ j ≤ 0.075*L ∧ 2*i+j ≤ 2*(14/29)*L := by
  intro L i j
  have lp : 0 < L := by dsimp [L]; linarith only [height]
  obtain ⟨rowValid,mark,high,passes⟩ := pairs_read lp large hit
  have prime := (mem_markedPrimes.mp mark).1
  obtain ⟨grossCap,betaCap⟩ := marked_caps lp mark
  unfold HeadTailHighMarkSupport.pass moduliAt capAt at passes
  simp only [ite_eq_right prime.ne_one,Nat.sub_zero] at passes
  let xs := primeWord d.primeFactors
  have word : xs ∈ acceptedWords (reference n) terminal (marked L p) (markChecked p) :=
    primeWord_mem passes
  have ordinary (q : ℕ) (hq : q ∈ xs) : q ∈ ordinarySet (reference n) :=
    List.mem_toFinset.mpr ((accepted_word_sublist word).subset hq)
  have lower (q : ℕ) (hq : q ∈ xs) : 3 ≤ q := (mem_ordinarySet.mp (ordinary q hq)).2.1
  have ord := (accepted_word_descending word).imp (fun h => charge_mono h.le)
  have nonneg (q : ℕ) (_ : q ∈ xs) : 0 ≤ charge q := Int.natCast_nonneg _
  have cubic (q : ℕ) (hq : q ∈ xs) : 3*charge q ≤ terminal q := by
    obtain ⟨w,hw,hmem⟩ := choices q (ordinary q hq)
    exact EulerScoreLaw.terminal_support (lower q hq) hmem hw
  have checked : markChecked p = true := by simp [markChecked,prime.ne_one]
  have first (q : ℕ) (qs : List ℕ) (_ : xs = q::qs) (unchecked : markChecked p = false) :
      2*charge q < (marked L p:ℤ) := by rw [checked] at unchecked; contradiction
  have chosen := envelope_scaledIntCharge (by norm_num [delta] : 0 < delta)
    (prefix_budget ord nonneg cubic first (mem_filter.mp word).2)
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
  change log (p:ℝ)+delta*(marked L p:ℝ) ≤ 0.55*L at grossCap
  change 2*log (p:ℝ)+delta*(marked L p:ℝ) ≤ 2*(14/29)*L at betaCap
  change log (d:ℝ) ≤ delta*(marked L p:ℝ) at dLog
  have jCap := jLow.trans dLog
  refine ⟨(add_le_add iLow jCap).trans grossCap,?_,
    (add_le_add (mul_le_mul_of_nonneg_left iLow (by norm_num)) jCap).trans betaCap⟩
  have safe := mul_le_mul_of_nonneg_right
    (by norm_num : 2*(14/29:ℝ)-2*0.4459 ≤ 0.075) lp.le
  calc
    j ≤ delta*(marked L p:ℝ) := jCap
    _ ≤ 2*(14/29)*L - 2*log (p:ℝ) :=
      le_sub_iff_add_le.mpr (by simpa only [add_comm] using betaCap)
    _ ≤ 2*(14/29)*L - 2*(0.4459*L) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left high.le (by norm_num)) _
    _ = (2*(14/29)-2*0.4459)*L := by ring
    _ ≤ 0.075*L := safe

theorem boxes_geometry {n : ℕ} {terminal : ℕ → ℤ} {h : ℝ}
    (height : 1 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (scale : logReference n=h*log 2) {k : Cell} (hit : k∈boxes n terminal) :
    (k.1:ℝ)+k.2 ≤ 0.55*h ∧ (k.2:ℝ) ≤ 0.075*h ∧ 2*(k.1:ℝ)+k.2 ≤ 2*(14/29)*h := by
  obtain ⟨⟨d,p⟩,mem,rfl⟩ := mem_image.mp hit
  have geom := dyadic_logs height large choices mem
  dsimp only [boxIndex] at *
  simp only [scale] at geom
  have l2 := log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨(mul_le_mul_iff_right₀ l2).mp ?_,(mul_le_mul_iff_right₀ l2).mp ?_,
    (mul_le_mul_iff_right₀ l2).mp ?_⟩
  · convert geom.1 using 1 <;> ring_nf
  · convert geom.2.1 using 1 <;> ring_nf
  · convert geom.2.2 using 1 <;> ring_nf

private theorem moduli_below_center {X : ℝ} {M N A : ℕ} (xp : 0 < X)
    (height : 968 ≤ log X) (mp : 0 < M) (np : 0 < N)
    (area : log (M:ℝ)+log (N:ℝ) ≤ (11/20:ℝ)*log X) (center : X/2≤A) :
    4*M*N≤A := by
  have mr : (0:ℝ)<M := by exact_mod_cast mp
  have nr : (0:ℝ)<N := by exact_mod_cast np
  have base : log (2:ℝ) ≤ 1 := by linarith only [log_two_lt_d9]
  have four : log (4:ℝ)=2*log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]
    norm_num
  have cap : (4:ℝ)*M*N ≤ X/2 := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity : (4:ℝ)*M≠0) nr.ne',log_mul (by norm_num : (4:ℝ)≠0) mr.ne',
      log_div xp.ne' (by norm_num : (2:ℝ)≠0),four]
    linarith only [base,area,height]
  exact_mod_cast cap.trans center

theorem high_on_ray {n A B : ℕ} {terminal : ℕ → ℤ} {h : ℝ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (hn : 2 ≤ n)
    (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 1398 ≤ h) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (scale : logReference n=h*log 2)
    (radius : 0.4851*(2:ℝ)^(h/2) ≤ (halfRadius (B-A):ℝ))
    {V0 : ℝ} (volume : 0.56/(0.124*(h*log 2)) ≤ V0) :
    |triangularMean (shiftWidth (logReference n)) (fun s => highContribution n A B s terminal)| ≤
      0.0004*((halfRadius (B-A):ℝ)*V0) := by
  let L := logReference n
  let X := reference n
  let T := boxes n terminal
  let r : ℝ := halfRadius (B-A)
  let F (k : Cell) (s : ℕ) := scoreBox (B-A) A L (primeAxis n k.1) (ordinaryAxis n k.2)
    HeadTailHighMarkSupport.sign (rankAt terminal) s
  let price (k : Cell) := 0.063*(r/2*highPrimeEta (h*log 2)*(D r k/2+3*V h r k))
  have hL : 968 ≤ L := by
    change 968 ≤ logReference n
    rw [scale]
    linarith only [mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ)≤2)),
      log_two_gt_d9]
  have lp : 0 < L := by linarith only [hL]
  have heightOne : 1 ≤ L := by linarith only [hL]
  have xp : 0 < X := by dsimp [X,reference]; positivity
  have identity : (fun s => highContribution n A B s terminal) =
      (fun s => ∑ k∈T, F k s) := funext fun s => high_contribution_eq_boxes lp large choices
  rw [identity,mean_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have geo (k : Cell) (hk : k∈T) := boxes_geometry heightOne large choices scale hk
  apply PureMarkRay1398.high_payment T _ height radius volume
    (fun k hk => (geo k hk).1) (fun k hk => (geo k hk).2.1) (fun k hk => (geo k hk).2.2)
  intro k hk
  let P : ℕ := 2^k.1
  let N : ℕ := 2^k.2
  have ppos : 0 < P := by dsimp [P]; positivity
  have npos : 0 < N := by dsimp [N]; positivity
  have long (p : ℕ) (hp : p∈primeAxis n k.1) : p∈Ico P (2*P) :=
    (mem_filter.mp (mem_filter.mp hp).1).1
  have short (d : ℕ) (hd : d∈ordinaryAxis n k.2) : N≤d ∧ d<2*N ∧ Odd d := by
    obtain ⟨win,odd⟩ := mem_filter.mp ((mem_filter.mp hd).1)
    exact ⟨(mem_Ico.mp win).1,(mem_Ico.mp win).2,odd⟩
  have marks (p : ℕ) (hp : p∈primeAxis n k.1) :
      p ∈ markedPrimes L ∧ exp (0.4455*L) ≤ (p:ℝ) := by
    obtain ⟨_,mark,high⟩ := mem_filter.mp hp
    have pp := (mem_markedPrimes.mp mark).1.pos
    refine ⟨mark,(le_log_iff_exp_le (Nat.cast_pos.mpr pp)).mp ?_⟩
    change 0.4459*L < log (p:ℝ) at high
    linarith only [high,lp]
  have jcard : (ordinaryAxis n k.2).card ≤ N := by
    have bound := card_le_card (show ordinaryAxis n k.2 ⊆ Ico N (2*N) from
      fun d hd => mem_Ico.mpr ⟨(short d hd).1,(short d hd).2.1⟩)
    simpa only [Nat.card_Ico,show 2*N-N=N by omega] using bound
  have center : X/2≤(A:ℝ) := by
    have sq : 2*n≤n^2 := by simpa only [pow_two] using Nat.mul_le_mul_right n hn
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by
      dsimp only [X,reference]
      exact_mod_cast (show n^2+2*n≤A*2 by omega))
  have cap : 4*P*N≤A := by
    apply moduli_below_center xp hL ppos npos _ center
    dsimp only [P,N]
    push_cast
    rw [log_pow,log_pow]
    change _ ≤ (11/20:ℝ)*logReference n
    rw [scale,← add_mul,← mul_assoc]
    convert mul_le_mul_of_nonneg_right (geo k hk).1 (log_nonneg (by norm_num : (1:ℝ)≤2))
      using 1
    ring_nf
  have fits (p : ℕ) (hp : p∈primeAxis n k.1) (d : ℕ) (hd : d∈ordinaryAxis n k.2) :
      0 < p*d ∧ Odd (p*d) ∧ p*d≤A := by
    obtain ⟨pl,pu⟩ := mem_Ico.mp (long p hp)
    obtain ⟨dl,du,odd⟩ := short d hd
    have po : Odd p := (mem_filter.mp ((mem_filter.mp hp).1)).2
    exact ⟨Nat.mul_pos (ppos.trans_le pl) (npos.trans_le dl),po.mul odd,
      (Nat.mul_le_mul pu.le du.le).trans (by calc
        (2*P)*(2*N) = 4*P*N := by ring
        _ ≤ A := cap)⟩
  have ⟨start,stop⟩ := PrefixRectangle.actual_window_scale hn ha hab hb (fold := 1) (by decide)
  have Xeq : (2:ℝ)^h = X := by
    rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2),mul_comm,← scale]
    exact exp_log xp
  have atShift (s : ℕ) : |F k s| ≤ price k := by
    have estimate := PureMarkPhysical1398.score_box theta hL (X:=X/2) (by positivity)
      wide ppos npos (primeAxis n k.1) (ordinaryAxis n k.2) HeadTailHighMarkSupport.sign
      (rankAt terminal) s long short marks jcard (fun d _ => by simp [HeadTailHighMarkSupport.sign])
      fits (by simpa [X] using start) (by simpa [X] using stop)
    refine estimate.trans_eq ?_
    unfold price pureDiagonal pureNonzero D V
    dsimp only [M,N,P,dyad,L,r]
    push_cast
    rw [Xeq,← scale]
  have Wpos : 0 < shiftWidth L := by simp [shiftWidth]
  change |triangularMean (shiftWidth L) (F k)| ≤ price k
  apply abs_le.mpr
  constructor
  · rw [← mean_const Wpos (-price k)]
    exact mean_mono fun u _ v _ => (abs_le.mp (atShift (u+v))).1
  · rw [← mean_const Wpos (price k)]
    exact mean_mono fun u _ v _ => (abs_le.mp (atShift (u+v))).2

#print axioms boxes_geometry
#print axioms high_on_ray

end
end OppermannP2.PureMarkWindow1398
