import PureMarkWindow1398
import PureMarkSupport1230
import PureMarkPhysical1230
import PureMarkWeightedBox1077

/-! The actual large marked prime contribution at the lowered seam. -/
namespace OppermannP2.PureMarkWindow1230

open Real Finset TentTailCount
open ScoreSievePhysicalAxes ScoreSievePhysicalPackets ScoreSievePhysical ScoreSieveLevels
open ScoreSieveShiftedAssembly ScoreSieveDyadicBudget ScoreSieveWordMasks
open ScoreSieveScoreGeometry ScoreSievePhysicalFootprint ScoreSieveFirstLayer
open ScoreSieveShiftedMass (triangularMean shiftWidth mean_const mean_mono)
open EulerScoreLaw (charge delta law charge_mono)
open LegendreP2.FullScore (Cell)
open HeadTailHighMarkRemainder (ordinaryAxis rankAt boxIndex)
open MonotoneHighMarkBoxAudit (scoreBox)
open PrefixPureRay PrefixCrossedConstantsAudit
open PureMarkBox1398 (pureDiagonal pureNonzero)
open PureMarkSupport1230 (pairs boxes primeAxis highContribution pairs_read high_contribution_eq_boxes)
open PureMarkRay1230 (shortCut eta)
open private marked_caps from PureMarkWindow1398
open ScoreSievePhysicalSupport (prefix_budget)
open private log_prod_bounds from OppermannP2.Analytic.ScoreSievePhysicalFootprint
open private mean_sum from OppermannP2.Analytic.HeadTail.PrefixAssemblyAudit
open private M dyad from OppermannP2.Analytic.HeadTail.PrefixPureGeometryAudit
open private odd_box_card from ImprovedFrequencyDiagonal
open private pairs_odd from PureMarkSupport1230

noncomputable section
open scoped Classical

private theorem dyadic_logs {n d p : ℕ} {b : ℝ} {terminal : ℕ → ℤ}
    (height : 1 ≤ logReference n) (bp : 0 ≤ b) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (hit : (d,p) ∈ pairs n 0 b terminal) :
    let L := logReference n
    let i := (p.log2:ℝ)*log 2
    let j := (d.log2:ℝ)*log 2
    i+j ≤ 0.55*L ∧ j ≤ (2*(14/29)-2*b)*L ∧ 2*i+j ≤ 2*(14/29)*L := by
  intro L i j
  have lp : 0 < L := by dsimp [L]; linarith only [height]
  obtain ⟨rowValid,mark,high,passes⟩ := pairs_read lp bp large hit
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
  change b*L < log (p:ℝ) at high
  change log (p:ℝ)+delta*(marked L p:ℝ) ≤ 0.55*L at grossCap
  change 2*log (p:ℝ)+delta*(marked L p:ℝ) ≤ 2*(14/29)*L at betaCap
  change log (d:ℝ) ≤ delta*(marked L p:ℝ) at dLog
  have jCap := jLow.trans dLog
  refine ⟨(add_le_add iLow jCap).trans grossCap,?_,
    (add_le_add (mul_le_mul_of_nonneg_left iLow (by norm_num)) jCap).trans betaCap⟩
  calc
    j ≤ delta*(marked L p:ℝ) := jCap
    _ ≤ 2*(14/29)*L - 2*log (p:ℝ) :=
      le_sub_iff_add_le.mpr (by simpa only [add_comm] using betaCap)
    _ ≤ 2*(14/29)*L - 2*(b*L) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left high.le (by norm_num)) _
    _ = (2*(14/29)-2*b)*L := by ring

theorem boxes_geometry_at {n : ℕ} {b : ℝ} {terminal : ℕ → ℤ} {h : ℝ}
    (height : 1 ≤ logReference n) (bp : 0 ≤ b) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (scale : logReference n=h*log 2) {k : Cell} (hit : k∈boxes n b terminal) :
    (k.1:ℝ)+k.2 ≤ 0.55*h ∧ (k.2:ℝ) ≤ (2*(14/29)-2*b)*h ∧
      2*(k.1:ℝ)+k.2 ≤ 2*(14/29)*h := by
  obtain ⟨⟨d,p⟩,mem,rfl⟩ := mem_image.mp hit
  have geom := dyadic_logs height bp large choices mem
  dsimp only [boxIndex] at *
  simp only [scale] at geom
  have l2 := log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨(mul_le_mul_iff_right₀ l2).mp ?_,(mul_le_mul_iff_right₀ l2).mp ?_,
    (mul_le_mul_iff_right₀ l2).mp ?_⟩
  · convert geom.1 using 1 <;> ring_nf
  · convert geom.2.1 using 1 <;> ring_nf
  · convert geom.2.2 using 1 <;> ring_nf

theorem boxes_geometry {n : ℕ} {b : ℝ} {terminal : ℕ → ℤ} {h : ℝ}
    (height : 1 ≤ logReference n) (boundary : 0.4444 ≤ b) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (scale : logReference n=h*log 2) {k : Cell} (hit : k∈boxes n b terminal) :
    (k.1:ℝ)+k.2 ≤ 0.55*h ∧ (k.2:ℝ) ≤ shortCut*h ∧ 2*(k.1:ℝ)+k.2 ≤ 2*(14/29)*h := by
  obtain ⟨degree, short, marked⟩ := boxes_geometry_at height
    (show 0 ≤ b by linarith only [boundary]) large choices scale hit
  have hp : 0 ≤ h := by
    rw [scale] at height
    exact (pos_of_mul_pos_left (by linarith only [height]) (log_nonneg (by norm_num))).le
  have safe : 2*(14/29:ℝ)-2*b ≤ shortCut := by unfold shortCut; linarith only [boundary]
  exact ⟨degree, short.trans (mul_le_mul_of_nonneg_right safe hp), marked⟩

private theorem moduli_below_center {X : ℝ} {M N A : ℕ} (xp : 0 < X)
    (height : 8 ≤ log X) (mp : 0 < M) (np : 0 < N)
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

theorem high_on_ray {n A B : ℕ} {b : ℝ} {terminal : ℕ → ℤ} {h : ℝ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (hn : 2 ≤ n)
    (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 1230 ≤ h) (boundary : 0.4444 ≤ b) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (scale : logReference n=h*log 2)
    (radius : 0.4851*(2:ℝ)^(h/2) ≤ (halfRadius (B-A):ℝ))
    {V0 : ℝ} (volume : 0.56/(0.124*(h*log 2)) ≤ V0) :
    |triangularMean (shiftWidth (logReference n)) (fun s => highContribution n A B s b terminal)| ≤
      0.00156645*((halfRadius (B-A):ℝ)*V0) := by
  let L := logReference n
  let X := reference n
  let T := boxes n b terminal
  let r : ℝ := halfRadius (B-A)
  let F (k : Cell) (s : ℕ) := scoreBox (B-A) A L (primeAxis n b k.1) (ordinaryAxis n k.2)
    HeadTailHighMarkSupport.sign (rankAt terminal) s
  let price (k : Cell) := 0.065*(r/2*eta b (h*log 2)*(D r k/2+3*V h r k))
  have hL : 850 ≤ L := by
    change 850 ≤ logReference n
    rw [scale]
    linarith only [mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ)≤2)),
      log_two_gt_d9]
  have lp : 0 < L := by linarith only [hL]
  have bp : 0 ≤ b := by linarith only [boundary]
  have bc : 100 ≤ b*L := by
    exact (by norm_num : (100:ℝ) ≤ 0.4444*850).trans
      (mul_le_mul boundary hL (by norm_num) bp)
  have heightOne : 1 ≤ L := by linarith only [hL]
  have xp : 0 < X := by dsimp [X,reference]; positivity
  have identity : (fun s => highContribution n A B s b terminal) =
      (fun s => ∑ k∈T, F k s) := funext fun s => high_contribution_eq_boxes lp bp large choices
  rw [identity,mean_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have geo (k : Cell) (hk : k∈T) := boxes_geometry heightOne boundary large choices scale hk
  apply PureMarkRay1230.high_payment T _ boundary height radius volume
    (fun k hk => (geo k hk).1) (fun k hk => (geo k hk).2.1) (fun k hk => (geo k hk).2.2)
  intro k hk
  let P : ℕ := 2^k.1
  let N : ℕ := 2^k.2
  have ppos : 0 < P := by dsimp [P]; positivity
  have npos : 0 < N := by dsimp [N]; positivity
  have long (p : ℕ) (hp : p∈primeAxis n b k.1) : p∈Ico P (2*P) :=
    (mem_filter.mp (mem_filter.mp hp).1).1
  have short (d : ℕ) (hd : d∈ordinaryAxis n k.2) : N≤d ∧ d<2*N ∧ Odd d := by
    obtain ⟨win,odd⟩ := mem_filter.mp ((mem_filter.mp hd).1)
    exact ⟨(mem_Ico.mp win).1,(mem_Ico.mp win).2,odd⟩
  have marks (p : ℕ) (hp : p∈primeAxis n b k.1) :
      p ∈ markedPrimes L ∧ b*L ≤ log (p:ℝ) := by
    obtain ⟨_,mark,high⟩ := mem_filter.mp hp
    exact ⟨mark,high.le⟩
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
    apply moduli_below_center xp (by linarith only [hL]) ppos npos _ center
    dsimp only [P,N]
    push_cast
    rw [log_pow,log_pow]
    change _ ≤ (11/20:ℝ)*logReference n
    rw [scale,← add_mul,← mul_assoc]
    convert mul_le_mul_of_nonneg_right (geo k hk).1 (log_nonneg (by norm_num : (1:ℝ)≤2))
      using 1
    ring_nf
  have fits (p : ℕ) (hp : p∈primeAxis n b k.1) (d : ℕ) (hd : d∈ordinaryAxis n k.2) :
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
    have estimate := PureMarkPhysical1230.score_box theta lp bc boundary (X:=X/2) (by positivity)
      wide ppos npos (primeAxis n b k.1) (ordinaryAxis n k.2) HeadTailHighMarkSupport.sign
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

/-- Physical pure prime rectangles, with their actual taper amplitude
and with the weighted diagonal. The short axes below sixteen are handled
by a separate direct discrepancy estimate. -/
theorem weighted_box_mean_at_1077 {n A B : ℕ} {terminal : ℕ → ℤ} {h : ℝ} {k : Cell}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (hn : 2 ≤ n)
    (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 1077 ≤ h) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (scale : logReference n=h*log 2) (hit : k ∈ boxes n 0.4 terminal) (shortIndex : 4 ≤ k.2) :
    let L := logReference n
    let r := (halfRadius (B-A):ℝ)
    let w := min (1-ScoreSieveMarked.richert*(k.1:ℝ)/h) (1-ScoreSieveMarked.richert*0.4)
    let price := w*ShiftedIdentityTensor.weightedEnergyPrice (2^(k.1-1)) (2^k.2) (reference n)
      r (1/2) (eta 0.4 L ^ 2/(2^k.1:ℕ))
    |triangularMean (shiftWidth L) (fun s => scoreBox (B-A) A L (primeAxis n 0.4 k.1)
      (ordinaryAxis n k.2) HeadTailHighMarkSupport.sign (rankAt terminal) s)| ≤ price := by
  intro L r w price
  have hL : 746 ≤ L := by
    change 746 ≤ logReference n
    rw [scale]
    linarith only [mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ) ≤ 2)),
      log_two_gt_d9]
  have lp : 0 < L := by linarith only [hL]
  have hp : 0 < h := by linarith only [height]
  have bc : 100 ≤ (0.4:ℝ)*L := by linarith only [hL]
  let P : ℕ := 2^(k.1-1)
  let N : ℕ := 2^k.2
  let I := primeAxis n 0.4 k.1
  let J := ordinaryAxis n k.2
  have marks (p : ℕ) (hp : p ∈ I) : p ∈ markedPrimes L ∧ (0.4:ℝ)*L ≤ log (p:ℝ) := by
    obtain ⟨_, mark, high⟩ := mem_filter.mp hp
    exact ⟨mark, high.le⟩
  have pbox (p : ℕ) (hp : p ∈ I) : p ∈ Ico (2^k.1) (2*2^k.1) :=
    (mem_filter.mp (mem_filter.mp hp).1).1
  have podd (p : ℕ) (hp : p ∈ I) : Odd p := (mem_filter.mp (mem_filter.mp hp).1).2
  have pLog (p : ℕ) (pm : p ∈ I) : (k.1:ℝ)*log 2 ≤ log (p:ℝ) := by
    rw [← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast (mem_Ico.mp (pbox p pm)).1)
  have occupied : I.Nonempty := by
    obtain ⟨⟨d,p⟩, mem, eq⟩ := mem_image.mp hit
    obtain ⟨_, mark, high, _⟩ := pairs_read lp (by norm_num : (0:ℝ) ≤ 0.4) large mem
    have pod : Odd p := (pairs_odd large mem).2
    exact ⟨p, mem_filter.mpr
      ⟨mem_oddAxis.mpr ⟨congrArg Prod.fst eq, pod⟩, mark, high⟩⟩
  obtain ⟨p0, mem0⟩ := occupied
  have pPrime := (mem_markedPrimes.mp (marks p0 mem0).1).1
  have index0 : 0 < k.1 := by
    by_contra! eq
    have zero : k.1 = 0 := Nat.eq_zero_of_le_zero eq
    have fit := (mem_Ico.mp (pbox p0 mem0)).2
    rw [zero] at fit
    norm_num at fit
    have primeLower := pPrime.two_le
    omega
  have power : 2*P = (2:ℕ)^k.1 := by
    dsimp [P]
    rw [mul_comm, ← pow_succ, show k.1-1+1=k.1 by omega]
  have ppos : 0 < P := by dsimp [P]; positivity
  have npos : 0 < N := by dsimp [N]; positivity
  have size : 16 ≤ N := by
    dsimp [N]
    exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) shortIndex
  have even : Even N := by
    obtain ⟨j, eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k.2 ≠ 0)
    refine ⟨2^j, ?_⟩
    dsimp [N]
    rw [eq, pow_succ]
    omega
  have short (d : ℕ) (hd : d ∈ J) : N ≤ d ∧ d < 2*N ∧ Odd d := by
    obtain ⟨win,odd⟩ := mem_filter.mp ((mem_filter.mp hd).1)
    exact ⟨(mem_Ico.mp win).1, (mem_Ico.mp win).2, odd⟩
  have density : (J.card:ℝ) ≤ (1/2:ℝ)*N := by
    have rough := odd_box_card J npos short
    have twice : 2*J.card ≤ N+1 := by exact_mod_cast (show 2*(J.card:ℝ) ≤ (N:ℝ)+1 by linarith)
    obtain ⟨j,eq⟩ := even
    have precise : 2*J.card ≤ N := by omega
    have cast : 2*(J.card:ℝ) ≤ (N:ℝ) := by exact_mod_cast precise
    linarith only [cast]
  have markLog (p : ℕ) (pm : p ∈ I) : (k.1:ℝ)/h ≤ log (p:ℝ)/L := by
    rw [div_le_div_iff₀ hp lp, show L=h*log 2 from scale]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_right (pLog p pm) hp.le
  have amplitude (p : ℕ) (pm : p ∈ I) : markWeight L p ≤ w := by
    have coeff : 0 ≤ ScoreSieveMarked.richert := by norm_num
    have bound := mul_le_mul_of_nonneg_left (markLog p pm) coeff
    have cut := mul_le_mul_of_nonneg_left ((le_div_iff₀ lp).mpr (marks p pm).2) coeff
    unfold w
    refine le_min ?_ ?_
    · unfold markWeight
      convert sub_le_sub_left bound (1:ℝ) using 1 <;> ring
    · unfold markWeight
      convert sub_le_sub_left cut (1:ℝ) using 1 <;> ring
  have wp : 0 < w := ((markWeight_bounds lp (marks p0 mem0).1).1).trans_le (amplitude p0 mem0)
  have long : I ⊆ Ico (2*P) (4*P) := by
    intro p pm
    rw [show 4*P=2*(2*P) by ring, power]
    exact pbox p pm
  have area := (boxes_geometry_at (by linarith only [hL]) (by norm_num : (0:ℝ) ≤ 0.4)
    large choices scale hit).1
  obtain ⟨start, stop⟩ := PrefixRectangle.actual_window_scale hn ha hab hb (fold := 1) (by decide)
  have center : reference n/2 ≤ (A:ℝ) := by
    apply (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mp
    simpa using start
  have cap : 4*(2*P)*N ≤ A := by
    apply moduli_below_center (X:=reference n) (by positivity) (by linarith only [hL]) (by positivity)
      npos _ center
    have logAxis (j : ℕ) : log ((2^j:ℕ):ℝ) = (j:ℝ)*log 2 := by
      simp only [Nat.cast_pow,Nat.cast_ofNat,log_pow]
    rw [power,show N=(2:ℕ)^k.2 from rfl,logAxis,logAxis]
    change _ ≤ (11/20:ℝ)*logReference n
    rw [scale, ← add_mul, ← mul_assoc]
    convert mul_le_mul_of_nonneg_right area (log_nonneg (by norm_num : (1:ℝ) ≤ 2)) using 1
    ring_nf
  have fits (p : ℕ) (pm : p ∈ I) (d : ℕ) (dm : d ∈ J) :
      0 < p*d ∧ Odd (p*d) ∧ p*d ≤ A := by
    obtain ⟨pl, pu⟩ := mem_Ico.mp (long pm)
    obtain ⟨dl, du, od⟩ := short d dm
    refine ⟨Nat.mul_pos (by omega) (npos.trans_le dl), (podd p pm).mul od, ?_⟩
    exact (Nat.mul_le_mul pu.le du.le).trans (by
      calc (4*P)*(2*N) = 4*(2*P)*N := by ring
           _ ≤ A := cap)
  let F (s : ℕ) := scoreBox (B-A) A L I J HeadTailHighMarkSupport.sign (rankAt terminal) s
  have each (s : ℕ) : |F s| ≤ price := by
    have raw := PureMarkWeightedBox1077.score_box_price theta lp bc wp (X:=reference n)
      (by positivity) wide ppos size even I J HeadTailHighMarkSupport.sign (rankAt terminal) s
      long podd short marks amplitude density (fun d _ => by simp [HeadTailHighMarkSupport.sign])
      fits (by convert (show (reference n/2)/2 ≤ (A:ℝ)/2 by simpa using start) using 1 <;> ring)
      (by simpa using stop)
    change |F s| ≤ w*ShiftedIdentityTensor.weightedEnergyPrice P N (reference n)
      r (1/2) (eta 0.4 L ^ 2/(2^k.1:ℕ))
    rw [← power]
    simpa only [F,r,Nat.cast_mul,Nat.cast_ofNat] using raw
  have Wpos : 0 < shiftWidth L := by simp [shiftWidth]
  change |triangularMean (shiftWidth L) F| ≤ price
  apply abs_le.mpr
  constructor
  · rw [← mean_const Wpos (-price)]
    exact mean_mono fun u _ v _ => (abs_le.mp (each (u+v))).1
  · rw [← mean_const Wpos price]
    exact mean_mono fun u _ v _ => (abs_le.mp (each (u+v))).2

#print axioms boxes_geometry
#print axioms high_on_ray
#print axioms weighted_box_mean_at_1077

end
end OppermannP2.PureMarkWindow1230
