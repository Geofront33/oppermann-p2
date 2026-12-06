import OppermannP2.Analytic.HeadTail.HeadTailPhysicalAudit
import OppermannP2.Analytic.ScoreSieveCofactorDensity
import OppermannP2.Analytic.ScoreSieveNarrowPrimeMass
import OppermannP2.Analytic.ScoreSieveFoldGeometry

/-! A short rectangle with two compulsory primes in one band pays the
square of its reciprocal mass, independently of its other factors. -/
namespace OppermannP2.HeadTailPairDensity

open Finset Real
open LegendreP2.DyadicPrimeMass (Theta4)
open LegendreP2.DusartReduction (D)
open OppermannP2.ExplicitPrimeEstimates (reciprocal_difference reciprocalRadius reciprocalRadius_antitone)
open ScoreSieveCofactorDensity ScoreSieveCoprime
open private mass_inclusive from OppermannP2.Analytic.ExplicitPrimeEstimates

noncomputable section

def mass (P : Finset ℕ) : ℝ := ∑ p∈P,(p:ℝ)⁻¹

/-- Inclusive prime-band estimate valid well below the logarithmic
height used by the original two-prime top-box estimate. -/
def bandBound (a b : ℝ) : ℝ := (b-a)/a+reciprocalRadius a+2*exp (-a)

theorem mass_le_band (theta : Theta4) (P : Finset ℕ) {a b : ℝ}
    (lo : 4 ≤ a) (ab : a ≤ b)
    (support : ∀ q∈P, q.Prime ∧ exp a ≤ (q:ℝ) ∧ (q:ℝ) ≤ exp b) :
    mass P ≤ bandBound a b := by
  have ap : 0 < a := by linarith only [lo]
  have bp : 0 < b := ap.trans_le ab
  have e2 : 2 ≤ exp a := by linarith only [add_one_le_exp a,lo]
  have fp : 0 < ⌊exp a⌋₊ := by
    apply (Nat.floor_pos).mpr
    linarith only [e2]
  have half : exp a/2 ≤ (⌊exp a⌋₊:ℝ) := by
    linarith only [Nat.lt_floor_add_one (exp a),e2]
  have bound := mass_inclusive P (exp_le_exp.mpr ab) fp
    (Nat.floor_le (exp_pos a).le) support
  have e := (abs_le.mp (reciprocal_difference theta e2 (by simpa only [log_exp] using lo)
    (exp_le_exp.mpr ab))).2
  simp only [D,log_exp] at e
  have inv := inv_anti₀ (by positivity : 0 < exp a/2) half
  rw [inv_div,div_eq_mul_inv,←exp_neg] at inv
  have main : log (b/a) ≤ (b-a)/a := by
    have h := log_le_sub_one_of_pos (div_pos bp ap)
    convert h using 1
    field_simp [ap.ne']
  rw [log_div bp.ne' ap.ne'] at main
  unfold mass bandBound
  linarith only [bound,e,inv,main]

theorem bandBound_anti_left_mono_right {a a' b' b : ℝ}
    (ap : 0 < a) (left : a ≤ a') (inside : a' ≤ b') (right : b' ≤ b) :
    bandBound a' b' ≤ bandBound a b := by
  have ap' := ap.trans_le left
  have n0 : 0 ≤ b'-a' := sub_nonneg.mpr inside
  have ratio : (b'-a')/a' ≤ (b-a)/a :=
    (div_le_div_of_nonneg_left n0 ap left).trans
      (div_le_div_of_nonneg_right (sub_le_sub right left) ap.le)
  have rad := reciprocalRadius_antitone ap left
  have ep := exp_le_exp.mpr (neg_le_neg left)
  unfold bandBound
  linarith only [ratio,rad,ep]

/-- Count a required set of distinct divisors without restrictions on
the remaining factor. The factorial is independent of the cofactors. -/
theorem card_of_hits (S P : Finset ℕ) (k : ℕ) {N : ℝ}
    (np : 0 ≤ N) (range : ∀ m∈S, 0 < m ∧ (m:ℝ) < 2*N)
    (cover : ∀ m∈S, ∃ C∈P.powersetCard k, (∏ p∈C,p)∣m) :
    (S.card:ℝ) ≤ 2*N*(mass P^k/(k.factorial:ℝ)) :=
  (card_le_divisor_mass S (P.powersetCard k) np range cover).trans
    (mul_le_mul_of_nonneg_left (DistinctProductMass.mass_le P (fun q => by positivity) k)
      (by positivity))

def PairSupport (P S : Finset ℕ) : Prop :=
  ∀ m∈S, ∃ q∈P, ∃ r∈P, q≠r ∧ q*r∣m

theorem card_of_pair (S P : Finset ℕ) {N : ℝ}
    (np : 0 ≤ N) (range : ∀ m∈S, 0 < m ∧ (m:ℝ) < 2*N)
    (cover : PairSupport P S) :
    (S.card:ℝ) ≤ N*mass P^2 := by
  have h := card_of_hits S P 2 np range (fun m hm => by
    obtain ⟨q,hq,r,hr,ne,d⟩ := cover m hm
    refine ⟨{q,r},mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
    · simp [insert_subset,hq,hr]
    · simp [ne]
    · simpa [prod_insert,ne] using d)
  norm_num [Nat.factorial_succ] at h
  linarith only [h]

theorem card_of_one (S P : Finset ℕ) {N : ℝ}
    (np : 0 ≤ N) (range : ∀ m∈S, 0 < m ∧ (m:ℝ) < 2*N)
    (cover : ∀ m∈S, ∃ q∈P, q∣m) :
    (S.card:ℝ) ≤ 2*N*mass P := by
  simpa using card_of_hits S P 1 np range (fun m hm => by
    obtain ⟨q,hq,d⟩ := cover m hm
    exact ⟨{q},mem_powersetCard.mpr ⟨singleton_subset_iff.mpr hq,by simp⟩,by simpa using d⟩)

theorem card_of_band_pair (theta : Theta4) (S P : Finset ℕ) {N a b : ℝ}
    (np : 0 ≤ N) (range : ∀ m∈S, 0 < m ∧ (m:ℝ) < 2*N)
    (cover : PairSupport P S) (lo : 4 ≤ a) (ab : a ≤ b)
    (support : ∀ q∈P, q.Prime ∧ exp a ≤ (q:ℝ) ∧ (q:ℝ) ≤ exp b) :
    (S.card:ℝ) ≤ N*(bandBound a b)^2 :=
  (card_of_pair S P np range cover).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by unfold mass; positivity) (mass_le_band theta P lo ab support) 2) np)

private theorem folded_range {S : Finset ℕ} {N e : ℕ}
    (np : 0 < N) (ep : 0 < e) (box : S⊆Ico N (2*N)) :
    ∀ m∈dividedAxis S e, 0 < m ∧ (m:ℝ) < 2*(quotientBase N e:ℝ) := by
  intro m hm
  obtain ⟨lo,hi⟩ := mem_Ico.mp (dividedAxis_box ep box hm)
  exact ⟨(quotientBase_pos np ep).trans_le lo,by exact_mod_cast hi⟩

/-- A fold missing the entire band retains both required primes. -/
theorem card_fold_of_pair {S P : Finset ℕ} {N e : ℕ}
    (np : 0 < N) (ep : 0 < e) (box : S⊆Ico N (2*N))
    (cover : PairSupport P S) (prime : ∀ p∈P, p.Prime)
    (no_hit : ∀ p∈P, ¬p∣e) :
    ((dividedAxis S e).card:ℝ) ≤ (quotientBase N e:ℝ)*mass P^2 := by
  apply card_of_pair _ P (by positivity) (folded_range np ep box)
  intro m hm
  obtain ⟨q,hq,r,hr,ne,d⟩ := cover (e*m) ((mem_dividedAxis ep).mp hm)
  have qa : q∣m := (prime q hq).dvd_mul.mp ((dvd_mul_right q r).trans d) |>.resolve_left (no_hit q hq)
  have ra : r∣m := (prime r hr).dvd_mul.mp ((dvd_mul_left r q).trans d) |>.resolve_left (no_hit r hr)
  exact ⟨q,hq,r,hr,ne,((Nat.coprime_primes (prime q hq) (prime r hr)).mpr ne).mul_dvd_of_dvd_of_dvd qa ra⟩

/-- If at most one of a row's two compulsory primes can divide the
fold, every quotient has a prime in the surviving band. -/
theorem card_fold_of_one_survivor {S P : Finset ℕ} {N e : ℕ}
    (np : 0 < N) (ep : 0 < e) (box : S⊆Ico N (2*N))
    (cover : PairSupport P S) (prime : ∀ p∈P, p.Prime)
    (no_pair : ∀ q∈P, ∀ r∈P, q≠r → ¬q*r∣e) :
    ((dividedAxis S e).card:ℝ) ≤ 2*(quotientBase N e:ℝ)*mass (P.filter (fun p => ¬p∣e)) := by
  apply card_of_one _ _ (by positivity) (folded_range np ep box)
  intro m hm
  obtain ⟨q,hq,r,hr,ne,d⟩ := cover (e*m) ((mem_dividedAxis ep).mp hm)
  by_cases qe : q∣e
  · have nr : ¬r∣e := fun re => no_pair q hq r hr ne
      (((Nat.coprime_primes (prime q hq) (prime r hr)).mpr ne).mul_dvd_of_dvd_of_dvd qe re)
    exact ⟨r,mem_filter.mpr ⟨hr,nr⟩,
      ((prime r hr).dvd_mul.mp ((dvd_mul_left r q).trans d)).resolve_left nr⟩
  · exact ⟨q,mem_filter.mpr ⟨hq,qe⟩,
      ((prime q hq).dvd_mul.mp ((dvd_mul_right q r).trans d)).resolve_left qe⟩

theorem no_hit_of_small_fold {P : Finset ℕ} {e : ℕ} {a : ℝ} (ep : 0 < e)
    (edge : ∀ p∈P, exp a ≤ (p:ℝ)) (small : (e:ℝ) < exp a) :
    ∀ p∈P, ¬p∣e := by
  intro q hq d
  have le : (q:ℝ) ≤ e := by exact_mod_cast Nat.le_of_dvd ep d
  exact (not_lt_of_ge ((edge q hq).trans le)) small

theorem no_pair_of_small_fold {P : Finset ℕ} {e : ℕ} {a : ℝ} (ep : 0 < e)
    (edge : ∀ p∈P, exp a ≤ (p:ℝ)) (small : (e:ℝ) < exp (2*a)) :
    ∀ p∈P, ∀ q∈P, p≠q → ¬p*q∣e := by
  intro p hp q hq _ d
  have le : (p:ℝ)*q ≤ e := by exact_mod_cast Nat.le_of_dvd ep d
  have both := mul_le_mul (edge p hp) (edge q hq) (exp_pos a).le (Nat.cast_nonneg p)
  rw [←exp_add,←two_mul] at both
  exact (not_lt_of_ge (both.trans le)) small

def primeBand (a b : ℝ) : Finset ℕ :=
  (Icc ⌈exp a⌉₊ ⌊exp b⌋₊).filter Nat.Prime

theorem mem_primeBand {p : ℕ} {a b : ℝ} :
    p∈primeBand a b ↔ p.Prime ∧ exp a ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp b := by
  simp only [primeBand,mem_filter,mem_Icc,Nat.ceil_le,Nat.le_floor_iff (exp_pos b).le]
  tauto

open ScoreSieveScoreGeometry (Envelope scoreSum scoreSum_le_budget scoreSum_append scoreSum_cons scoreSum_nil)
open ScoreSievePhysicalFootprint (eulerCharge charge_rounding)
open private log_prod_bounds from OppermannP2.Analytic.ScoreSievePhysicalFootprint
open EulerScoreLaw (delta charge_mono)

/-- The head and the last selected suffix factor belong to the same
narrow physical prime band. The remaining short factors stay arbitrary. -/
theorem pair_from_tail_of_lt {head pivot : ℕ} {mid tail : List ℕ} {mark cap gross budget N : ℝ}
    (np : 0 < N) (lower_box : N ≤ (head:ℝ)*(pivot::tail).prod)
    (hxLt : pivot < head)
    (prime : ∀ q∈head::(mid++pivot::tail), q.Prime ∧ 3 ≤ q)
    (budget0 : 0 ≤ budget) (budget_fit : mark+budget ≤ gross)
    (envelope : Envelope eulerCharge budget (head::(mid++pivot::tail)))
    (before : eulerCharge head+scoreSum eulerCharge tail <
      mark+scoreSum eulerCharge (head::(mid++pivot::tail))-cap) :
    let d := gross-cap
    let F := 3*d/2-log N
    let P := primeBand (d/2-F-delta) (d/2+F)
    head∈P ∧ pivot∈P ∧ head≠pivot ∧ head*pivot ∣ head*(pivot::tail).prod := by
  intro d F P
  let xs := head::(mid++pivot::tail)
  let total := mark+scoreSum eulerCharge xs
  let deficit := gross-total
  let qScore := eulerCharge head
  let xScore := eulerCharge pivot
  let w := scoreSum eulerCharge tail
  let s := qScore+w+xScore
  have pivot_mem : pivot∈xs := by simp [xs]
  have head_mem : head∈xs := by simp [xs]
  have hq := prime head head_mem
  have hx := prime pivot pivot_mem
  have prices : xScore ≤ qScore := by
    change delta*(EulerScoreLaw.charge pivot:ℝ) ≤ delta*(EulerScoreLaw.charge head:ℝ)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast charge_mono hxLt.le) (by norm_num)
  have lp : xs=(head::mid)++pivot::tail := rfl
  have env' : Envelope eulerCharge budget ((head::mid)++pivot::tail) := envelope
  have pay := HeadTailSelector.pivot_le_deficit_add_tail budget_fit env'
  rw [←lp] at pay
  have xc : xScore ≤ w+deficit := by
    change xScore < gross-total+w at pay
    linarith only [pay]
  have small : qScore+w < d-deficit := by
    change qScore+w < total-cap at before
    dsimp only [d,deficit]
    linarith only [before]
  have ne := HeadTailPhysical.near_pair_of_tail small prices xc
  change d/2-(3*d/2-s-deficit) < xScore ∧
    xScore ≤ qScore ∧ qScore < d/2+(3*d/2-s-deficit) at ne
  have nneg (q : ℕ) (hq : q∈xs) : 0 ≤ eulerCharge q :=
    (log_nonneg (by exact_mod_cast (prime q hq).1.one_lt.le)).trans
      (charge_rounding (prime q hq).2).1
  have ok := scoreSum_le_budget budget0 nneg envelope
  have deficit0 : 0 ≤ deficit := by
    dsimp only [deficit,total]
    linarith only [ok,budget_fit]
  have factors (q : ℕ) (h : q∈head::pivot::tail) : 3 ≤ q := by
    apply (prime q ?_).2
    simp only [List.mem_cons] at h
    rcases h with eq|eq|hq'
    · simp [eq]
    · simp [eq]
    · simp [hq']
  have product := (log_prod_bounds factors).1
  have logBound : log N ≤ s := by
    refine (log_le_log np lower_box).trans ?_
    simp only [List.prod_cons,Nat.cast_mul, scoreSum_cons] at product ⊢
    change _ ≤ qScore+w+xScore
    linarith only [product]
  have slack : 3*d/2-s-deficit ≤ F := by
    dsimp only [F]
    linarith only [logBound,deficit0]
  have headRound := charge_rounding hq.2
  have pivotRound := charge_rounding hx.2
  change log (head:ℝ) ≤ qScore ∧ qScore ≤ log (head:ℝ)+delta at headRound
  change log (pivot:ℝ) ≤ xScore ∧ xScore ≤ log (pivot:ℝ)+delta at pivotRound
  have hn : (0:ℝ) < head := Nat.cast_pos.mpr hq.1.pos
  have pn : (0:ℝ) < pivot := Nat.cast_pos.mpr hx.1.pos
  have commonLo : d/2-F ≤ xScore := ((sub_le_sub_left slack (d/2)).trans_lt ne.1).le
  have headLo : d/2-F-delta ≤ log (head:ℝ) :=
    sub_le_iff_le_add.mpr ((commonLo.trans ne.2.1).trans headRound.2)
  have headHi : log (head:ℝ) ≤ d/2+F := by linarith only [ne.2.2,headRound.1,slack]
  have pivotLo : d/2-F-delta ≤ log (pivot:ℝ) := sub_le_iff_le_add.mpr (commonLo.trans pivotRound.2)
  have pivotHi : log (pivot:ℝ) ≤ d/2+F := by linarith only [ne.2.1,ne.2.2,pivotRound.1,slack]
  exact ⟨mem_primeBand.mpr ⟨hq.1,(le_log_iff_exp_le hn).mp headLo,(log_le_iff_le_exp hn).mp headHi⟩,
    mem_primeBand.mpr ⟨hx.1,(le_log_iff_exp_le pn).mp pivotLo,(log_le_iff_le_exp pn).mp pivotHi⟩,
    hxLt.ne',⟨tail.prod,by simp [Nat.mul_assoc]⟩⟩

/-- A wholly ordered word gives the required order of the two short factors. -/
theorem pair_from_tail {head pivot : ℕ} {mid tail : List ℕ} {mark cap gross budget N : ℝ}
    (np : 0 < N) (lower_box : N ≤ (head:ℝ)*(pivot::tail).prod)
    (order : (head :: (mid++pivot::tail)).Pairwise (· > ·))
    (prime : ∀ q∈head::(mid++pivot::tail), q.Prime ∧ 3 ≤ q)
    (budget0 : 0 ≤ budget) (budget_fit : mark+budget ≤ gross)
    (envelope : Envelope eulerCharge budget (head::(mid++pivot::tail)))
    (before : eulerCharge head+scoreSum eulerCharge tail <
      mark+scoreSum eulerCharge (head::(mid++pivot::tail))-cap) :
    let d := gross-cap
    let F := 3*d/2-log N
    let P := primeBand (d/2-F-delta) (d/2+F)
    head∈P ∧ pivot∈P ∧ head≠pivot ∧ head*pivot ∣ head*(pivot::tail).prod :=
  pair_from_tail_of_lt np lower_box ((List.pairwise_cons.mp order).1 _ (by simp))
    prime budget0 budget_fit envelope before

theorem card_fold_band_pair (theta : Theta4) {S P : Finset ℕ} {N e : ℕ} {a b : ℝ}
    (np : 0 < N) (ep : 0 < e) (box : S⊆Ico N (2*N)) (cover : PairSupport P S)
    (lo : 4 ≤ a) (ab : a ≤ b)
    (support : ∀ p∈P, p.Prime ∧ exp a ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp b)
    (small : (e:ℝ) < exp a) :
    ((dividedAxis S e).card:ℝ) ≤ (quotientBase N e:ℝ)*(bandBound a b)^2 := by
  have bound := card_fold_of_pair np ep box cover (fun p hp => (support p hp).1)
    (no_hit_of_small_fold ep (fun p hp => (support p hp).2.1) small)
  exact bound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold mass; positivity)
    (mass_le_band theta P lo ab support) 2) (Nat.cast_nonneg _))

theorem card_fold_band_survivor (theta : Theta4) {S P : Finset ℕ} {N e : ℕ} {a b : ℝ}
    (np : 0 < N) (ep : 0 < e) (box : S⊆Ico N (2*N)) (cover : PairSupport P S)
    (lo : 4 ≤ a) (ab : a ≤ b)
    (support : ∀ p∈P, p.Prime ∧ exp a ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp b)
    (small : (e:ℝ) < exp (2*a)) :
    ((dividedAxis S e).card:ℝ) ≤ 2*(quotientBase N e:ℝ)*bandBound a b := by
  have bound := card_fold_of_one_survivor np ep box cover (fun p hp => (support p hp).1)
    (no_pair_of_small_fold ep (fun p hp => (support p hp).2.1) small)
  exact bound.trans (mul_le_mul_of_nonneg_left
    (mass_le_band theta _ lo ab (fun p hp => support p (mem_filter.mp hp).1)) (by positivity))

/-- The squared linear envelope for the reciprocal mass has one
closed geometric moment, independent of the number of dyadic cells. -/
theorem geometric_square_moment {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (n : ℕ) :
    (∑ k∈range n,q^k*((k:ℝ)+1)^2) ≤ (1+q)/(1-q)^3 := by
  let z := 1-q
  have zp : 0 < z := sub_pos.mpr q1
  let F (k : ℕ) : ℝ := q^k*(((k:ℝ)+1)^2/z+2*q*((k:ℝ)+1)/z^2+q*(1+q)/z^3)
  have step (k : ℕ) : F k-F (k+1)=q^k*((k:ℝ)+1)^2 := by
    dsimp only [F]
    rw [pow_succ,Nat.cast_succ]
    field_simp [zp.ne']
    unfold z
    ring
  have identity (m : ℕ) : (∑ k∈range m,q^k*((k:ℝ)+1)^2)=F 0-F m := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,ih,←step]; ring
  have f0 : F 0=(1+q)/(1-q)^3 := by
    dsimp [F,z]
    field_simp [sub_ne_zero.mpr q1.ne']
    ring
  rw [identity,f0]
  exact sub_le_self _ (by dsimp only [F]; positivity)


/-- A box above the singleton cutoff forces the genuine suffix route.
The pair witness can therefore be read from the physical selector. -/
theorem pair_from_route_of_row_order {xs : List ℕ} (parts : ScoreSieveScoreGeometry.Pieces xs)
    {mark cap gross budget N cutoff : ℝ}
    (cutoff1 : 1 ≤ cutoff) (top : cutoff < N)
    (lower_box : N ≤ (ScoreSievePhysicalFootprint.rowFactor parts:ℝ))
    (order : (parts.pre++parts.suf).Pairwise (· > ·)) (prime : ∀ q∈xs, q.Prime ∧ 3 ≤ q ∧ (q:ℝ) ≤ cutoff)
    (budget0 : 0 ≤ budget) (budget_fit : mark+budget ≤ gross)
    (envelope : Envelope eulerCharge budget xs) (route : HeadTailPhysical.Route mark cap parts) :
    let d := gross-cap
    let F := 3*d/2-log N
    let P := primeBand (d/2-F-delta) (d/2+F)
    ∃ q∈P, ∃ r∈P, q≠r ∧ q*r∣ScoreSievePhysicalFootprint.rowFactor parts := by
  intro d F P
  have np : 0 < N := (show (0:ℝ) < 1 by norm_num).trans_le (cutoff1.trans top.le)
  have not_empty (hp : parts.pre=[]) (hs : parts.suf=[]) : False := by
    have low : N ≤ 1 := by simpa [ScoreSievePhysicalFootprint.rowFactor,hp,hs] using lower_box
    exact (not_lt_of_ge (low.trans cutoff1)) top
  cases route with
  | long_only _ hp _ hs => exact (not_empty hp hs).elim
  | split _ chosen =>
    cases chosen with
    | empty _ hp hs => exact (not_empty hp hs).elim
    | head q hp hs _ =>
      have hq : q∈xs := by rw [parts.join]; simp [hp,hs]
      have low : N ≤ (q:ℝ) := by simpa [ScoreSievePhysicalFootprint.rowFactor,hp,hs] using lower_box
      exact ((not_lt_of_ge (low.trans (prime q hq).2.2)) top).elim
    | tail q pivot tail hp hs before _ =>
      have join : xs = q::(parts.mid++pivot::tail) := by
        simpa only [hp,hs,List.singleton_append,List.cons_append,List.nil_append] using parts.join
      have lo : N ≤ (q:ℝ)*(pivot::tail).prod := by
        simpa [ScoreSievePhysicalFootprint.rowFactor,hp,hs,Nat.cast_mul] using lower_box
      have ordered : (q::pivot::tail).Pairwise (· > ·) := by simpa [hp,hs] using order
      have pivot_lt : pivot < q := (List.pairwise_cons.mp ordered).1 _ (by simp)
      have primed (p : ℕ) (hp : p∈q::(parts.mid++pivot::tail)) : p.Prime ∧ 3≤p := by
        obtain ⟨pp,p3,_⟩ := prime p (join.symm ▸ hp)
        exact ⟨pp,p3⟩
      have near := pair_from_tail_of_lt np lo pivot_lt primed budget0 budget_fit (join ▸ envelope)
        (join ▸ before)
      obtain ⟨hq,hpivot,hne,div⟩ := near
      exact ⟨q,hq,pivot,hpivot,hne,by simpa [ScoreSievePhysicalFootprint.rowFactor,hp,hs] using div⟩

/-- The original wholly ordered selector supplies the row order by restriction. -/
theorem pair_from_route {xs : List ℕ} (parts : ScoreSieveScoreGeometry.Pieces xs)
    {mark cap gross budget N cutoff : ℝ}
    (cutoff1 : 1 ≤ cutoff) (top : cutoff < N)
    (lower_box : N ≤ (ScoreSievePhysicalFootprint.rowFactor parts:ℝ))
    (order : xs.Pairwise (· > ·)) (prime : ∀ q∈xs, q.Prime ∧ 3 ≤ q ∧ (q:ℝ) ≤ cutoff)
    (budget0 : 0 ≤ budget) (budget_fit : mark+budget ≤ gross)
    (envelope : Envelope eulerCharge budget xs) (route : HeadTailPhysical.Route mark cap parts) :
    let d := gross-cap
    let F := 3*d/2-log N
    let P := primeBand (d/2-F-delta) (d/2+F)
    ∃ q∈P, ∃ r∈P, q≠r ∧ q*r∣ScoreSievePhysicalFootprint.rowFactor parts := by
  have row_order : (parts.pre++parts.suf).Pairwise (· > ·) := by
    rw [parts.join,List.append_assoc] at order
    exact order.sublist ((List.Sublist.refl _).append (List.sublist_append_right parts.mid parts.suf))
  exact pair_from_route_of_row_order parts cutoff1 top lower_box row_order prime budget0 budget_fit envelope route

#print axioms mass_le_band
#print axioms bandBound_anti_left_mono_right
#print axioms card_of_band_pair
#print axioms card_fold_of_pair
#print axioms card_fold_of_one_survivor
#print axioms no_hit_of_small_fold
#print axioms no_pair_of_small_fold
#print axioms pair_from_tail_of_lt
#print axioms pair_from_tail
#print axioms pair_from_route_of_row_order
#print axioms pair_from_route
#print axioms card_fold_band_pair
#print axioms card_fold_band_survivor
#print axioms geometric_square_moment

end
end OppermannP2.HeadTailPairDensity
