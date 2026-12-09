import OccupiedBoxGeometry
import OppermannP2.Analytic.HeadTail.HeadTailWindowRectangleAudit
import Batteries.Tactic.OpenPrivate

/-! The actual low-mark short axis places two distinct primes in a narrow
band near its maximal size. This structure precedes the numerical ray
and controls both the ordinary and common-divisor-folded densities. -/
namespace OppermannP2.OccupiedWindowDensity

open Finset Real TentTailCount
open ScoreSievePhysicalAxes ScoreSieveShiftedAssembly ScoreSieveWordMasks ScoreSieveScoreGeometry
open ScoreSievePhysicalFootprint (eulerCharge)
open ScoreSieveCoprime (dividedAxis quotientBase)
open ScoreSieveDyadicBudget (gross)
open LegendreP2.DyadicPrimeMass (Theta4)
open LegendreP2.FullScore (Cell)
open HeadTailPairDensity (PairSupport primeBand pair_from_route_of_row_order)
open HeadTailKeyFibre (decodedPieces)
open HeadTailDecodedSupport (joined Local)
open OccupiedSupport (source sourceAt pairs boxes shortAxis gap gap_eq longFraction joined_ordinary row_read row_order)
open TailHeight (height2 height2_log)
open HeadTailWindowMoment (shortCap bandLow bandHigh lowerEdge windowMoment)
open EulerScoreLaw (charge delta law)
open PrefixCrossedMomentsAudit (dyad G)
open OccupiedBoxGeometry (source_geometry source_geometry_at box_bounds)
open private mark_gross word_envelope from OccupiedBoxGeometry
open private log_prod_bounds from OppermannP2.Analytic.ScoreSievePhysicalFootprint

noncomputable section
open scoped Classical

/-- All ordinary factors whose scores lie between the head and pivot
scores share their physical prime band, including ties in the Euler keys. -/
theorem intermediate_prime_mem_band {q : ℕ} {d deficit head tail pivot shortLog : ℝ}
    (prime : q.Prime) (odd : 3 ≤ q) (nonneg : 0 ≤ deficit)
    (before : head+tail < d-deficit) (pivot_cap : pivot ≤ tail+deficit)
    (lower : shortLog ≤ head+tail+pivot)
    (left : pivot ≤ eulerCharge q) (right : eulerCharge q ≤ head) :
    let F := 3*d/2-shortLog
    q ∈ primeBand (d/2-F-delta) (d/2+F) := by
  dsimp only
  have extremes := HeadTailPhysical.near_pair_of_tail before (left.trans right) pivot_cap
  dsimp only at extremes
  have rounded := ScoreSievePhysicalFootprint.charge_rounding odd
  have qp : (0:ℝ) < q := Nat.cast_pos.mpr prime.pos
  have low : d/2-(3*d/2-shortLog) ≤ pivot := by
    linarith only [nonneg,lower,extremes.1]
  have high : head ≤ d/2+(3*d/2-shortLog) := by
    linarith only [nonneg,lower,extremes.2.2]
  exact HeadTailPairDensity.mem_primeBand.mpr ⟨prime,
    (le_log_iff_exp_le qp).mp (sub_le_iff_le_add.mpr (low.trans (left.trans rounded.2))),
    (log_le_iff_le_exp qp).mp (rounded.1.trans (right.trans high))⟩

/-- Above the ordinary cutoff the short coordinate must contain a pivot. -/
private theorem middle_of_route {xs : List ℕ} (parts : Pieces xs)
    {mark cap limit budget N cutoff : ℝ} {p : ℕ}
    (cutoff1 : 1 ≤ cutoff) (top : cutoff < N)
    (lower : N ≤ (ScoreSievePhysicalFootprint.rowFactor parts:ℝ))
    (prime : ∀ q∈xs, q.Prime ∧ 3 ≤ q ∧ (q:ℝ) ≤ cutoff)
    (order : xs.Pairwise (fun q r => eulerCharge r ≤ eulerCharge q))
    (budget0 : 0 ≤ budget) (fit : mark+budget ≤ limit) (env : Envelope eulerCharge budget xs)
    (route : HeadTailPhysical.Route mark cap parts) (middle : p ∈ parts.mid) :
    let d := limit-cap
    let F := 3*d/2-log N
    p ∈ primeBand (d/2-F-delta) (d/2+F) := by
  have np : 0 < N := zero_lt_one.trans_le (cutoff1.trans top.le)
  have empty_case (hp : parts.pre = []) (hs : parts.suf = []) : False := by
    have degenerate : N ≤ 1 := by simpa [ScoreSievePhysicalFootprint.rowFactor,hp,hs] using lower
    exact (not_lt_of_ge (degenerate.trans cutoff1)) top
  cases route with
  | long_only _ hp _ hs => exact (empty_case hp hs).elim
  | split _ chosen =>
    cases chosen with
    | empty _ hp hs => exact (empty_case hp hs).elim
    | head q hp hs _ =>
      have hq : q ∈ xs := by rw [parts.join]; simp [hp,hs]
      have singleton : N ≤ (q:ℝ) := by simpa [ScoreSievePhysicalFootprint.rowFactor,hp,hs] using lower
      exact ((not_lt_of_ge (singleton.trans (prime q hq).2.2)) top).elim
    | tail q x rest hp hs before _ =>
      have join : xs = q::(parts.mid++x::rest) := by
        simpa only [hp,hs,List.singleton_append,List.cons_append,List.nil_append] using parts.join
      have hm : p ∈ xs := by rw [join]; simp [middle]
      have wordEq : (q::parts.mid)++x::rest = xs := join.symm
      have env' : Envelope eulerCharge budget ((q::parts.mid)++x::rest) := by
        rwa [wordEq]
      have stop := HeadTailSelector.pivot_le_deficit_add_tail fit env'
      rw [wordEq] at stop
      let deficit := limit-(mark+scoreSum eulerCharge xs)
      have nonneg : 0 ≤ deficit := by
        have total := scoreSum_le_budget budget0 (fun z hz =>
          (log_nonneg (by exact_mod_cast (prime z hz).1.one_lt.le)).trans
            (ScoreSievePhysicalFootprint.charge_rounding (prime z hz).2.1).1) env
        dsimp [deficit]
        linarith only [fit,total]
      have sorted : (q::(parts.mid++x::rest)).Pairwise (fun q r => eulerCharge r ≤ eulerCharge q) := by
        rwa [← join]
      have upper : eulerCharge p ≤ eulerCharge q :=
        (List.pairwise_cons.mp sorted).1 p (List.mem_append_left _ middle)
      have lowerScore : eulerCharge x ≤ eulerCharge p :=
        (List.pairwise_append.mp (List.pairwise_cons.mp sorted).2).2.2 p middle x List.mem_cons_self
      have size : N ≤ ((q::x::rest).prod:ℝ) := by
        simpa [ScoreSievePhysicalFootprint.rowFactor,hp,hs,List.prod_cons,Nat.cast_mul] using lower
      have factors (z : ℕ) (hz : z ∈ q::x::rest) : 3 ≤ z := by
        apply (prime z ?_).2.1
        rw [join]
        rcases List.mem_cons.mp hz with same | other
        · exact same ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ other)
      have shortLog := (log_le_log np size).trans (log_prod_bounds factors).1
      simp only [scoreSum_cons] at shortLog
      have reserve : eulerCharge q+scoreSum eulerCharge rest < limit-cap-deficit := by
        dsimp [deficit]
        linarith only [before]
      have pivot_cap : eulerCharge x ≤ scoreSum eulerCharge rest+deficit := by
        simpa only [deficit,add_comm] using stop.le
      exact intermediate_prime_mem_band (prime p hm).1 (prime p hm).2.1 nonneg
        reserve pivot_cap (by linarith only [shortLog]) lowerScore upper

private theorem local_envelope {n s : ℕ} {terminal : ℕ → ℤ} {a : MarkedAxes} {b : ℝ}
    (height : 1 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n), ∃ w>0, (terminal p,w)∈law p)
    (loc : Local n s terminal b a) :
    let B := delta*(markCap (reference n) a.1:ℝ)
    0 < a.1 ∧ 0 ≤ B ∧ log (a.1:ℝ)+B ≤ gross*logReference n ∧
      Envelope eulerCharge B (joined a 1) := by
  have cap : capAt (ScoreSieveLevels.base (logReference n)-s)
      (fun p => ScoreSieveLevels.marked (logReference n) p-s) a.1 =
      markCap (reference n) a.1-s := by
    by_cases unit : a.1=1 <;> simp [capAt,markCap,unit,logReference]
  have accept := loc.passes
  rw [cap] at accept
  have restored := accepted_mono
    (by exact_mod_cast Nat.sub_le (markCap (reference n) a.1) s :
      ((markCap (reference n) a.1-s:ℕ):ℤ) ≤ (markCap (reference n) a.1:ℤ)) accept
  have ordinary := joined_ordinary loc.ordinary
  have order : (joined a 1).Pairwise (fun p q => charge q ≤ charge p) :=
    loc.order.imp_of_mem (fun hp hq pq =>
      charge_le_of_key_le (ordinarySet_primes _ _ (ordinary _ hq))
        (ordinarySet_primes _ _ (ordinary _ hp)) (choices _ (ordinary _ hq)) (choices _ (ordinary _ hp)) pq)
  have lp : 0 < logReference n := by linarith only [height]
  obtain ⟨pos,cost⟩ := mark_gross lp loc.mark
  have eq : gross = (0.55:ℝ) := by norm_num [gross]
  exact ⟨pos,by positivity,by simpa only [eq] using cost,
    word_envelope height order ordinary choices restored⟩

theorem pair_above_cutoff_at {n s : ℕ} {terminal : ℕ → ℤ} {a : MarkedAxes} {N b : ℝ}
    (height : 1 ≤ logReference n) (bhi : b ≤ 0.467)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (inside : a∈sourceAt n s b terminal)
    (top : exp ((31/250:ℝ)*logReference n) < N) (within : N ≤ (product a.2.1:ℝ)) :
    let d := (gross-b)*logReference n
    let F := 3*d/2-log N
    let P := primeBand (d/2-F-delta) (d/2+F)
    ∃ q∈P,∃ r∈P,q≠r ∧ q*r∣product a.2.1 := by
  have loc := (source_geometry_at height bhi choices inside).1
  obtain ⟨_,b0,bfit,env⟩ := local_envelope height choices loc
  have primes (p : ℕ) (hp : p∈joined a 1) :
      p.Prime ∧ 3≤p ∧ (p:ℝ) ≤ exp ((31/250:ℝ)*logReference n) := by
    obtain ⟨a,b,c⟩ := mem_ordinarySet.mp (joined_ordinary loc.ordinary p hp)
    exact ⟨a,b,c.le⟩
  have lo : 1 ≤ exp ((31/250:ℝ)*logReference n) := by
    rw [← exp_zero]
    apply exp_le_exp.mpr
    linarith only [height]
  have pair := pair_from_route_of_row_order (decodedPieces a 1) lo top
    (by simpa only [row_read] using within) (row_order a) primes b0 bfit env loc.route
  dsimp only at pair ⊢
  rw [row_read] at pair
  have key : (gross-b)*logReference n=gross*logReference n-b*logReference n := by ring
  rwa [key]

theorem pair_above_cutoff {n s : ℕ} {terminal : ℕ → ℤ} {a : MarkedAxes} {N : ℝ}
    (height : 1 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (inside : a∈source n s terminal)
    (top : exp ((31/250:ℝ)*logReference n) < N) (within : N ≤ (product a.2.1:ℝ))
    : let d := gap*logReference n
      let F := 3*d/2-log N
      let P := primeBand (d/2-F-delta) (d/2+F)
      ∃ q∈P,∃ r∈P,q≠r ∧ q*r∣product a.2.1 :=
  pair_above_cutoff_at height (b:=longFraction) (by norm_num [longFraction]) choices inside top within

theorem middle_above_cutoff_at {n s : ℕ} {terminal : ℕ → ℤ} {a : MarkedAxes} {N b : ℝ}
    (height : 1 ≤ logReference n) (bhi : b ≤ 0.467)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (inside : a∈sourceAt n s b terminal)
    (top : exp ((31/250:ℝ)*logReference n) < N) (within : N ≤ (product a.2.1:ℝ))
    {p : ℕ} (middle : p ∈ a.2.2) :
    let d := (gross-b)*logReference n
    let F := 3*d/2-log N
    p ∈ primeBand (d/2-F-delta) (d/2+F) := by
  have loc := (source_geometry_at height bhi choices inside).1
  obtain ⟨_,b0,fit,env⟩ := local_envelope height choices loc
  have ordinary := joined_ordinary loc.ordinary
  have primes (q : ℕ) (hq : q ∈ joined a 1) :
      q.Prime ∧ 3≤q ∧ (q:ℝ) ≤ exp ((31/250:ℝ)*logReference n) := by
    obtain ⟨qp,q3,below⟩ := mem_ordinarySet.mp (ordinary q hq)
    exact ⟨qp,q3,below.le⟩
  have order : (joined a 1).Pairwise (fun q r => eulerCharge r ≤ eulerCharge q) :=
    loc.order.imp_of_mem (fun hq hr ord => by
      have charges := charge_le_of_key_le (primes _ hr).1 (primes _ hq).1
        (choices _ (ordinary _ hr)) (choices _ (ordinary _ hq)) ord
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast charges) (by norm_num [delta]))
  have cutoff1 : 1 ≤ exp ((31/250:ℝ)*logReference n) := by
    rw [← exp_zero]
    apply exp_le_exp.mpr
    linarith only [height]
  have middleWord : p ∈ (decodedPieces a 1).mid := by
    change p ∈ primeWord a.2.2
    rwa [← List.mem_toFinset,primeWord_toFinset]
  have key : (gross-b)*logReference n = gross*logReference n-b*logReference n := by ring
  dsimp only
  rw [key]
  exact middle_of_route (decodedPieces a 1) cutoff1 top
    (by simpa only [row_read] using within) primes order b0 fit env loc.route middleWord

theorem middle_above_cutoff {n s : ℕ} {terminal : ℕ → ℤ} {a : MarkedAxes} {N : ℝ}
    (height : 1 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (inside : a∈source n s terminal)
    (top : exp ((31/250:ℝ)*logReference n) < N) (within : N ≤ (product a.2.1:ℝ))
    {p : ℕ} (middle : p ∈ a.2.2) :
    let d := gap*logReference n
    let F := 3*d/2-log N
    p ∈ primeBand (d/2-F-delta) (d/2+F) :=
  middle_above_cutoff_at height (b:=longFraction) (by norm_num [longFraction])
    choices inside top within middle

private theorem middle_score_below_total {xs : List ℕ} (parts : Pieces xs) {mark cap : ℝ} {p : ℕ}
    (route : HeadTailPhysical.Route mark cap parts)
    (order : xs.Pairwise (fun q r => eulerCharge r ≤ eulerCharge q))
    (nn : ∀ q∈xs, 0 ≤ eulerCharge q)
    (rowSize : 2 ≤ (parts.pre++parts.suf).length) (middle : p ∈ parts.mid) :
    eulerCharge p < mark+scoreSum eulerCharge xs-cap := by
  cases route with
  | long_only _ hp _ hs => simp [hp,hs] at rowSize
  | split _ chosen =>
    cases chosen with
    | empty _ hp hs => simp [hp,hs] at rowSize
    | head q hp hs _ => simp [hp,hs] at rowSize
    | tail q pivot rest hp hs before _ =>
      have join : xs = q :: (parts.mid ++ pivot :: rest) := by
        simpa only [hp,hs,List.singleton_append,List.cons_append,List.nil_append] using parts.join
      have sorted : (q :: (parts.mid ++ pivot :: rest)).Pairwise
          (fun q r => eulerCharge r ≤ eulerCharge q) := join ▸ order
      have upper : eulerCharge p ≤ eulerCharge q :=
        (List.pairwise_cons.mp sorted).1 p (List.mem_append_left _ middle)
      have rest0 : 0 ≤ scoreSum eulerCharge rest := by
        unfold scoreSum
        apply List.sum_nonneg
        intro score member
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp member
        exact nn t (by rw [join]; simp [ht])
      exact upper.trans_lt ((le_add_of_nonneg_right rest0).trans_lt before)

private theorem score_sum_le_log_prod {xs : List ℕ} (factors : ∀ p∈xs, 3 ≤ p) :
    scoreSum eulerCharge xs ≤ 1.000456 * log (xs.prod:ℝ) := by
  induction xs with
  | nil => simp [scoreSum_nil]
  | cons q tail ih =>
    have q3 := factors q List.mem_cons_self
    have tp (p : ℕ) (hp : p∈tail) : 3 ≤ p := factors p (List.mem_cons_of_mem _ hp)
    have qpos : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
    have prodpos : (0:ℝ) < tail.prod := by
      exact_mod_cast LegendreP2.NestedGeometry.prod_pos (fun p hp => (by decide : 1 ≤ 3).trans (tp p hp))
    have qlog : (1.0986122885:ℝ) ≤ log (q:ℝ) := log_three_gt_d9.le.trans
      (log_le_log (by norm_num) (by exact_mod_cast q3))
    have charge : eulerCharge q ≤ 1.000456*log (q:ℝ) := by
      have rounded := (ScoreSievePhysicalFootprint.charge_rounding q3).2
      norm_num [delta] at rounded
      linarith only [rounded,qlog]
    rw [scoreSum_cons,List.prod_cons,Nat.cast_mul,log_mul qpos.ne' prodpos.ne',mul_add]
    exact add_le_add charge (ih tp)

/-- Before the stopping prime, the entire ordinary part of the long
coordinate is smooth at a threshold set by the occupied area. -/
theorem middle_smooth_bound_at {n s : ℕ} {terminal : ℕ → ℤ} {a : MarkedAxes} {b : ℝ}
    (height : 1 ≤ logReference n) (bhi : b ≤ 0.467)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (inside : a∈sourceAt n s b terminal)
    (rowSize : 2 ≤ (primeWord a.2.1).length) {p : ℕ} (middle : p ∈ a.2.2) :
    log (p:ℝ) < 1.000456*log ((((encode a).1*(encode a).2):ℕ):ℝ)-b*logReference n := by
  have loc := (source_geometry_at height bhi choices inside).1
  obtain ⟨markpos,_,_,_⟩ := local_envelope height choices loc
  have ordinary := joined_ordinary loc.ordinary
  have factors (q : ℕ) (hq : q ∈ joined a 1) : 3 ≤ q :=
    (mem_ordinarySet.mp (ordinary q hq)).2.1
  have order : (joined a 1).Pairwise (fun q r => eulerCharge r ≤ eulerCharge q) :=
    loc.order.imp_of_mem (fun hq hr ord => by
      have chargeOrder := charge_le_of_key_le (ordinarySet_primes _ _ (ordinary _ hr))
        (ordinarySet_primes _ _ (ordinary _ hq)) (choices _ (ordinary _ hr)) (choices _ (ordinary _ hq)) ord
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast chargeOrder) (by norm_num [delta]))
  have middleWord : p ∈ (decodedPieces a 1).mid := by
    change p ∈ primeWord a.2.2
    rwa [← List.mem_toFinset,primeWord_toFinset]
  have nonnegative (q : ℕ) (hq : q ∈ joined a 1) : 0 ≤ eulerCharge q := by
    have log0 := log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast (show 1 ≤ q by have := factors q hq; omega))
    exact log0.trans (ScoreSievePhysicalFootprint.charge_rounding (factors q hq)).1
  have listSize : 2 ≤ ((decodedPieces a 1).pre ++ (decodedPieces a 1).suf).length := by
    change 2 ≤ (((primeWord a.2.1).take 1)++((primeWord a.2.1).drop 1)).length
    simpa only [List.take_append_drop] using rowSize
  have small := middle_score_below_total (decodedPieces a 1) loc.route order nonnegative listSize middleWord
  have hit : p ∈ joined a 1 := by simp [joined,show p ∈ primeWord a.2.2 from middleWord]
  have wordprod : (joined a 1).prod = product a.2.1*product a.2.2 := by
    simp only [joined,List.prod_append]
    rw [mul_right_comm,← List.prod_append,List.take_append_drop,OccupiedSupport.word_product,
      OccupiedSupport.word_product]
  have wordpos : (0:ℝ) < (joined a 1).prod := by
    exact_mod_cast LegendreP2.NestedGeometry.prod_pos (fun q hq => (by decide : 1 ≤ 3).trans (factors q hq))
  have mr : (0:ℝ) < a.1 := Nat.cast_pos.mpr markpos
  have combinedLog : log ((((encode a).1*(encode a).2):ℕ):ℝ) =
      log (a.1:ℝ)+log ((joined a 1).prod:ℝ) := by
    rw [show (encode a).1*(encode a).2 = a.1*(joined a 1).prod by rw [wordprod]; simp only [encode]; ac_rfl,
      Nat.cast_mul,log_mul mr.ne' wordpos.ne']
  rw [combinedLog]
  have logmark := log_nonneg (show (1:ℝ) ≤ a.1 by exact_mod_cast markpos)
  have total := score_sum_le_log_prod factors
  have cost := (ScoreSievePhysicalFootprint.charge_rounding (factors p hit)).1.trans_lt small
  change log (p:ℝ) < log (a.1:ℝ)+scoreSum eulerCharge (joined a 1)-b*logReference n at cost
  linarith only [cost,total,logmark]

private theorem log_dyad_nat (j : ℕ) : log ((2^j:ℕ):ℝ) = (j:ℝ)*log 2 := by
  push_cast
  exact log_pow _ _

private theorem height2_log (n : ℕ) : height2 n*log 2 = logReference n := by
  unfold height2
  exact div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ) < 2)).ne'

private theorem height2_pos {n : ℕ} (height : 1 ≤ logReference n) : 0 < height2 n :=
  div_pos (by linarith only [height]) (log_pos (by norm_num))

private theorem pair_near_top {n s j : ℕ} {terminal : ℕ → ℤ} {a : MarkedAxes} {sigma : ℝ}
    (height : 1 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (inside : a∈source n s terminal) (sigma_cap : sigma < 3*gap/2-31/250)
    (near : shortCap gap (height2 n)-j ≤ sigma*height2 n)
    (lower : 2^j ≤ product a.2.1) :
    ∃ q∈primeBand (bandLow gap (height2 n) delta j) (bandHigh gap (height2 n) j),
      ∃ p∈primeBand (bandLow gap (height2 n) delta j) (bandHigh gap (height2 n) j),
        q≠p ∧ q*p∣product a.2.1 := by
  let L := logReference n
  let h := height2 n
  have logp : 0 < log (2:ℝ) := log_pos (by norm_num)
  have lEq : h*log 2=L := height2_log n
  have low : (31/250:ℝ)*h < (j:ℝ) := by
    have e := mul_lt_mul_of_pos_right sigma_cap (height2_pos height)
    dsimp only [shortCap] at near
    change shortCap gap h-(j:ℝ) ≤ sigma*h at near
    unfold shortCap at near
    linarith only [near,e]
  have cut : exp ((31/250:ℝ)*logReference n) < ((2^j:ℕ):ℝ) := by
    apply (lt_log_iff_exp_lt (Nat.cast_pos.mpr (by positivity : 0 < (2:ℕ)^j))).mp
    rw [log_dyad_nat,←height2_log n]
    simpa only [mul_assoc] using mul_lt_mul_of_pos_right low logp
  have got := pair_above_cutoff height choices inside cut (by exact_mod_cast lower)
  dsimp only at got
  have lo : (gap*L)/2-(3*(gap*L)/2-log ((2^j:ℕ):ℝ))-delta =
      bandLow gap h delta j := by rw [log_dyad_nat,←lEq]; unfold bandLow shortCap; ring
  have hi : (gap*L)/2+(3*(gap*L)/2-log ((2^j:ℕ):ℝ)) =
      bandHigh gap h j := by rw [log_dyad_nat,←lEq]; unfold bandHigh shortCap; ring
  change ∃ q∈primeBand ((gap*L)/2-(3*(gap*L)/2-log ((2^j:ℕ):ℝ))-delta)
      ((gap*L)/2+(3*(gap*L)/2-log ((2^j:ℕ):ℝ))),
    ∃ p∈primeBand ((gap*L)/2-(3*(gap*L)/2-log ((2^j:ℕ):ℝ))-delta)
      ((gap*L)/2+(3*(gap*L)/2-log ((2^j:ℕ):ℝ))),q≠p ∧ q*p∣product a.2.1 at got
  simpa only [lo,hi] using got

private theorem encoded_pos {n s : ℕ} {terminal : ℕ → ℤ} {a : MarkedAxes}
    (height : 1 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (inside : a∈source n s terminal) : 0 < (encode a).1 ∧ 0 < (encode a).2 := by
  obtain ⟨_,rowp,colp,_⟩ := source_geometry height choices inside
  exact ⟨rowp,colp⟩


theorem short_axis_box {n s : ℕ} {terminal : ℕ → ℤ} (j : ℕ)
    (height : 1 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p) :
    shortAxis n s terminal j⊆Ico (2^j) (2*(2^j)) := by
  intro m hm
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
  obtain ⟨inPairs,eq⟩ := mem_filter.mp hk
  obtain ⟨a,ha,rfl⟩ := mem_image.mp inPairs
  have pos := (encoded_pos height choices ha).1
  obtain ⟨left,right⟩ := (Nat.log2_eq_iff pos.ne').mp eq
  exact mem_Ico.mpr ⟨left,by simpa only [pow_succ,Nat.mul_comm] using right⟩

/-- The near-top projection of the original accepted low-mark support
is covered by two distinct primes in its actual score band. -/
theorem short_axis_pairs {n s j : ℕ} {terminal : ℕ → ℤ} {sigma : ℝ}
    (height : 1 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (sigma_cap : sigma < 3*gap/2-31/250)
    (near : shortCap gap (height2 n)-j ≤ sigma*height2 n) :
    PairSupport (primeBand (bandLow gap (height2 n) delta j) (bandHigh gap (height2 n) j))
      (shortAxis n s terminal j) := by
  intro m hm
  have left := (mem_Ico.mp (short_axis_box j height choices hm)).1
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
  obtain ⟨a,ha,rfl⟩ := mem_image.mp (mem_filter.mp hk).1
  exact pair_near_top height choices ha sigma_cap near left

/-- All occupied short axes in the top strip retain both compulsory
primes after division below one strip-wide threshold. -/
theorem folded_short_axis_pairs {n s j e : ℕ} {terminal : ℕ → ℤ} {sigma : ℝ}
    (height : 1 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (sigma_cap : sigma < 3*gap/2-31/250)
    (near : shortCap gap (height2 n)-j ≤ sigma*height2 n)
    (ep : 0 < e) (fold : (e:ℝ) < exp (lowerEdge gap sigma (height2 n) delta))
    {axis : Finset ℕ} (occupied : axis ⊆ shortAxis n s terminal j) :
    let P := primeBand (bandLow gap (height2 n) delta j) (bandHigh gap (height2 n) j)
    ((dividedAxis axis e).card:ℝ) ≤ (quotientBase (2^j) e:ℝ) * HeadTailPairDensity.mass P^2 := by
  intro P
  have cover := short_axis_pairs (s:=s) height choices sigma_cap near
  have edge : lowerEdge gap sigma (height2 n) delta ≤ bandLow gap (height2 n) delta j := by
    have l2 : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
    have diff : (gap/2-sigma)*height2 n ≤ gap*height2 n/2-(shortCap gap (height2 n)-j) := by
      calc
        _ = gap*height2 n/2-sigma*height2 n := by ring
        _ ≤ _ := sub_le_sub_left near _
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right diff l2) _
  have primeEdge (p : ℕ) (hp : p ∈ P) := HeadTailPairDensity.mem_primeBand.mp hp
  refine HeadTailPairDensity.card_fold_of_pair (by positivity) ep
    (occupied.trans (short_axis_box j height choices))
    (fun m hm => cover m (occupied hm)) (fun p hp => (primeEdge p hp).1) ?_
  exact HeadTailPairDensity.no_hit_of_small_fold ep
    (fun p hp => (exp_le_exp.mpr edge).trans (primeEdge p hp).2.1) fold

theorem lower_for_moments {n : ℕ} {sigma : ℝ} (height : 112 ≤ logReference n)
    (sigma_le : sigma ≤ 0.016) : 4 ≤ lowerEdge gap sigma (height2 n) delta := by
  unfold lowerEdge
  rw [mul_assoc,height2_log,gap_eq]
  norm_num [delta]
  nlinarith only [height,
    mul_nonneg (sub_nonneg.mpr sigma_le) (show 0 ≤ logReference n by linarith only [height])]

/-- The actual original low-mark P and U sums may use any subset of
the occupied boxes. Their local short densities are bounded by the
original full projection, which uses only physical rows. -/
theorem actual_rectangle_moment (theta : Theta4) {n s : ℕ} {terminal : ℕ → ℤ}
    (height : 112 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (T : Finset Cell) (included : T⊆boxes n s terminal)
    {rho : Cell → ℝ} {a t sigma : ℝ}
    (apos : 0 < a) (tpos : 0 < t) (sig : sigma ≤ 0.016)
    (dom : ∀ k∈T,rho k ≤ ((shortAxis n s terminal k.2).card:ℝ)/dyad k.2) :
    (∑ k∈T,rho k*dyad (a*k.1+(a+t)*k.2)) ≤
      dyad (a*(gross*height2 n)+t*shortCap gap (height2 n))*
        G a*windowMoment t gap sigma (height2 n) delta := by
  have geometry : 1 ≤ logReference n := le_trans (by norm_num) height
  have sigcap : sigma < 3*gap/2-31/250 := by rw [gap_eq]; linarith only [sig]
  rw [show gross = (0.55:ℝ) by norm_num [gross]]
  apply HeadTailWindowMoment.sum_rectangle_density theta T (shortAxis n s terminal)
    apos tpos (by norm_num [delta]) (lower_for_moments height sig)
    (fun k hk => (box_bounds geometry choices (included hk)).2.2)
  · intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    rw [shortCap,gap_eq,show 3*(0.1041:ℝ)/2 = 0.15615 by norm_num]
    exact (box_bounds geometry choices (included hk)).2.1
  · exact fun j _ => short_axis_box j geometry choices
  · exact dom
  · exact fun j _ near => short_axis_pairs geometry choices sigcap near

#print axioms pair_above_cutoff
#print axioms pair_above_cutoff_at
#print axioms intermediate_prime_mem_band
#print axioms middle_above_cutoff
#print axioms middle_above_cutoff_at
#print axioms middle_smooth_bound_at
#print axioms folded_short_axis_pairs
#print axioms actual_rectangle_moment

end
end OppermannP2.OccupiedWindowDensity
