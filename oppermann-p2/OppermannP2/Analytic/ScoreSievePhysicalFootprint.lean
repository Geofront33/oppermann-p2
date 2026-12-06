import OppermannP2.Analytic.ScoreSieveDyadicBudget
import OppermannP2.Analytic.ScoreSieveScoreGeometry
import OppermannP2.Analytic.ScoreSievePhysicalSupport
import OppermannP2.Analytic.ScoreSievePhysical

/-! Actual occupied dyadic rectangles inherit the score geometry. -/

namespace OppermannP2.ScoreSievePhysicalFootprint

open Real ScoreSieveScoreGeometry ScoreSieveDyadicBudget
open ScoreSieveFirstLayer ScoreSieveLevels ScoreSievePhysical
open LegendreP2.FullScore (Cell area area_eq)
open LegendreP2.NestedWeights (accepted)

noncomputable section

abbrev eulerCharge := scaledIntCharge EulerScoreLaw.delta EulerScoreLaw.charge

def rowFactor {xs : List ℕ} (v : Pieces xs) : ℕ := v.pre.prod * v.suf.prod

def columnFactor {xs : List ℕ} (v : Pieces xs) (mark : ℕ) : ℕ := mark * v.mid.prod

def ValidLevel (X : ℝ) (mark cap : ℕ) : Prop :=
  (mark = 1 ∧ cap = base (log X)) ∨
    (mark ∈ markedPrimes (log X) ∧ cap = marked (log X) mark)

/-- A route, even when given independently of its construction, supplies the
same score bounds as the greedy selection theorem. -/
theorem route_score_bounds {xs : List ℕ} {v : Pieces xs} {f : ℕ → ℝ} {A C B : ℝ}
    (hA : 0 < A) (hC : 0 ≤ C) (pos : ∀ q ∈ xs, 0 ≤ f q)
    (cap : ∀ q ∈ xs, f q ≤ C) (total : scoreSum f xs ≤ B)
    (route : Route f A B v) :
    v.rowScore f ≤ A + C ∧
    v.rowScore f + scoreSum f xs ≤ B + 4 * A / 3 ∧
    (A ≤ scoreSum f xs → A ≤ v.rowScore f) ∧
    (scoreSum f xs < A → v.mid = []) := by
  have pre_mem (p : ℕ) (hp : p ∈ v.pre) : p ∈ xs := by rw [v.join]; simp [hp]
  have suf_mem (p : ℕ) (hp : p ∈ v.suf) : p ∈ xs := by rw [v.join]; simp [hp]
  have mid_nonneg : 0 ≤ scoreSum f v.mid := scoreSum_nonneg (fun p hp => pos p (by rw [v.join]; simp [hp]))
  have balanced := v.score_balance f
  cases route with
  | small score pre mid suf =>
    simp only [Pieces.rowScore, pre, suf, scoreSum_nil, add_zero]
    exact ⟨by linarith only [score, hC], by linarith only [score, total, hA],
      fun h => (score.not_ge h).elim, fun _ => mid⟩
  | front s q pre suf low hit short dom nonempty =>
    have qcap := cap q (pre_mem q (by simp [pre]))
    have hr : v.rowScore f = scoreSum f s + f q := by simp [Pieces.rowScore, pre, suf]
    have hl : v.rowScore f ≤ 4 * A / 3 := by
      rw [hr]
      rcases short with h | h
      · linarith only [low, h]
      · obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil s nonempty
        have sumpos : ∀ t ∈ s.map f, 0 ≤ t := by
          intro t ht
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
          exact pos r (pre_mem r (by simp [pre, hr]))
        have hsingle : f p ≤ scoreSum f s :=
          List.single_le_sum sumpos (f p) (List.mem_map_of_mem hp)
        linarith only [h, dom p hp, hsingle]
    exact ⟨by linarith only [hr, low, qcap], by linarith only [hl, total],
      fun _ => hr ▸ hit, fun h => (by linarith only [h, hr, hit, balanced, mid_nonneg] : False).elim⟩
  | ends q r t z rest suf size low hit large lastBefore lastAfter dominates combined =>
    have rcap := cap r (suf_mem r (by simp [suf]))
    have hr : v.rowScore f = scoreSum f v.pre + f r + scoreSum f z := by
      simp only [Pieces.rowScore, suf, scoreSum_cons]
      ring
    exact ⟨by linarith only [hr, lastBefore, rcap], by linarith only [combined, large.2],
      fun _ => by linarith only [hr, lastAfter],
      fun h => (by linarith only [h, hr, lastAfter, balanced, mid_nonneg] : False).elim⟩

theorem charge_rounding {p : ℕ} (hp : 3 ≤ p) :
    log (p : ℝ) ≤ eulerCharge p ∧ eulerCharge p ≤ log (p : ℝ) + EulerScoreLaw.delta := by
  have hd : 0 < EulerScoreLaw.delta := by norm_num
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hlo := (div_le_iff₀ hd).mp (EulerScoreLaw.log_le_charge p)
  have hhi := (Nat.ceil_lt_add_one (div_nonneg (log_nonneg hpR) hd.le)).le
  change (EulerScoreLaw.charge p : ℝ) ≤ log (p : ℝ) / EulerScoreLaw.delta + 1 at hhi
  change log (p : ℝ) ≤ EulerScoreLaw.delta * (EulerScoreLaw.charge p : ℝ) ∧
    EulerScoreLaw.delta * (EulerScoreLaw.charge p : ℝ) ≤ log (p : ℝ) + EulerScoreLaw.delta
  rw [mul_comm EulerScoreLaw.delta]
  refine ⟨hlo, ?_⟩
  apply (mul_le_mul_of_nonneg_right hhi hd.le).trans_eq
  field_simp

private theorem log_ge_one {p : ℕ} (hp : 3 ≤ p) : 1 ≤ log (p : ℝ) := by
  have h := Real.le_log_one_add_of_nonneg (x := 2) (by norm_num)
  norm_num at h
  exact h.trans (log_le_log (by norm_num) (by exact_mod_cast hp))

private theorem log_prod_bounds {xs : List ℕ} (hp : ∀ p ∈ xs, 3 ≤ p) :
    log (xs.prod : ℝ) ≤ scoreSum eulerCharge xs ∧
      scoreSum eulerCharge xs ≤ (1 + EulerScoreLaw.delta) * log (xs.prod : ℝ) := by
  induction xs with
  | nil => simp
  | cons q qs ih =>
    have hq := hp q List.mem_cons_self
    have htail (p : ℕ) (h : p ∈ qs) := hp p (List.mem_cons_of_mem _ h)
    have qpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have qspos : (0 : ℝ) < qs.prod := by
      exact_mod_cast LegendreP2.NestedGeometry.prod_pos (fun p h => (by decide : 1 ≤ 3).trans (htail p h))
    have hqB := charge_rounding hq
    have extra := mul_le_mul_of_nonneg_left (log_ge_one hq) (by norm_num : 0 ≤ EulerScoreLaw.delta)
    obtain ⟨hlo, hhi⟩ := ih htail
    simp only [List.prod_cons, Nat.cast_mul, log_mul qpos.ne' qspos.ne', scoreSum_cons]
    constructor
    · linarith only [hlo, hqB.1]
    · linarith only [hhi, hqB.2, extra]

private theorem level_geometry {X : ℝ} (hL : 1000 ≤ log X)
    {p cap : ℕ} (hlevel : ValidLevel X p cap) :
    0 < p ∧ 0 < cap ∧ log (p : ℝ) ≤ columnCap * log X ∧
      log (p : ℝ) + EulerScoreLaw.delta * cap ≤ gross * log X ∧
      2 * log (p : ℝ) + EulerScoreLaw.delta * cap ≤ 2 * beta * log X := by
  have lp : 0 < log X := by linarith
  rcases hlevel with ⟨rfl, rfl⟩ | ⟨hp, rfl⟩
  · have hlarge : 13 ≤ gross * log X := by norm_num; linarith
    have h := (level_bounds (level := gross * log X) (by positivity)).2
    have hb : (base (log X) : ℝ) * EulerScoreLaw.delta ≤ gross * log X := h
    refine ⟨by decide, level_positive hlarge, ?_, ?_, ?_⟩
    · rw [Nat.cast_one, log_one]
      positivity
    · rw [Nat.cast_one, log_one, zero_add, mul_comm]
      exact hb
    · rw [Nat.cast_one, log_one, mul_zero, zero_add, mul_comm EulerScoreLaw.delta]
      have horder : gross ≤ 2 * beta := by norm_num
      exact hb.trans (mul_le_mul_of_nonneg_right horder lp.le)
  · obtain ⟨prime, hlo, hhi⟩ := mem_markedPrimes.mp hp
    have ppos : (0 : ℝ) < p := by exact_mod_cast prime.pos
    have ll := log_le_log (exp_pos _) hlo
    have lu := log_le_log ppos hhi.le
    rw [log_exp] at ll lu
    have tl := (le_div_iff₀ lp).mpr ll
    have tu := (div_le_iff₀ lp).mpr lu
    have h13 := (marked_exponent_bounds_at_1000 hL tl tu).1
    have h := (level_bounds (by linarith only [h13] :
      0 ≤ markedExponent (log (p : ℝ) / log X) * log X)).2
    change (marked (log X) p : ℝ) * EulerScoreLaw.delta ≤ _ at h
    have ht1 := mul_le_mul_of_nonneg_right (min_le_left
      (gross - log (p : ℝ) / log X) (2 * (beta - log (p : ℝ) / log X))) lp.le
    have ht2 := mul_le_mul_of_nonneg_right (min_le_right
      (gross - log (p : ℝ) / log X) (2 * (beta - log (p : ℝ) / log X))) lp.le
    change markedExponent (log (p : ℝ) / log X) * log X ≤ _ at ht1 ht2
    rw [sub_mul, div_mul_cancel₀ _ lp.ne'] at ht1
    rw [mul_assoc, sub_mul, div_mul_cancel₀ _ lp.ne'] at ht2
    refine ⟨prime.pos, level_positive h13, lu, ?_, ?_⟩
    · have hh := le_sub_iff_add_le.mp (h.trans ht1)
      simpa only [add_comm, mul_comm EulerScoreLaw.delta] using hh
    · rw [show 2 * (beta * log X - log (p : ℝ)) =
        2 * beta * log X - 2 * log (p : ℝ) by ring] at ht2
      have hh := le_sub_iff_add_le.mp (h.trans ht2)
      simpa only [add_comm, mul_comm EulerScoreLaw.delta] using hh

theorem product_of_parts {xs : List ℕ} (v : Pieces xs) (p : ℕ) :
    (rowFactor v : ℝ) * columnFactor v p = (p : ℝ) * xs.prod := by
  have h := congrArg (fun ys : List ℕ => (ys.prod : ℝ)) v.join
  simp only [List.prod_append, Nat.cast_mul] at h
  simp only [rowFactor, columnFactor, Nat.cast_mul]
  rw [h]
  ring

theorem factors_pos {xs : List ℕ} (v : Pieces xs) {p : ℕ} (pp : 0 < p)
    (positive : ∀ q ∈ xs, 1 ≤ q) : 0 < rowFactor v ∧ 0 < columnFactor v p := by
  have hpre : 0 < v.pre.prod :=
    LegendreP2.NestedGeometry.prod_pos (fun q hq => positive q (by rw [v.join]; simp [hq]))
  have hmid : 0 < v.mid.prod :=
    LegendreP2.NestedGeometry.prod_pos (fun q hq => positive q (by rw [v.join]; simp [hq]))
  have hsuf : 0 < v.suf.prod :=
    LegendreP2.NestedGeometry.prod_pos (fun q hq => positive q (by rw [v.join]; simp [hq]))
  exact ⟨Nat.mul_pos hpre hsuf, Nat.mul_pos pp hmid⟩

/-- Every actual word occupying the rectangle certifies its footprint.
The crossed diagonal lower bound is inherited separately from the upper
endpoint of the row box. -/
theorem of_euler_route {X : ℝ} (xp : 0 < X) (hL : 1000 ≤ log X)
    {xs : List ℕ} (v : Pieces xs) {p cap : ℕ} (hlevel : ValidLevel X p cap)
    (ordinary : ∀ q ∈ xs, 3 ≤ q ∧ (q : ℝ) ≤ exp ((31 / 250 : ℝ) * log X))
    (env : Envelope eulerCharge (EulerScoreLaw.delta * (cap : ℝ)) xs)
    (route : Route eulerCharge (alpha * log X) (EulerScoreLaw.delta * (cap : ℝ)) v)
    (k : Cell)
    (rowBox : 2 ^ k.1 ≤ rowFactor v ∧ rowFactor v < 2 * 2 ^ k.1)
    (columnBox : 2 ^ k.2 ≤ columnFactor v p) :
    Footprint X {k} ∧
      (alpha * log X ≤ scoreSum eulerCharge xs → X ^ physicalAlpha / 2 ≤ LegendreP2.FullScore.row k) := by
  let L := log X
  let A := alpha * L
  let budget := EulerScoreLaw.delta * (cap : ℝ)
  let m := rowFactor v
  let c := columnFactor v p
  have lp : 0 < L := by dsimp [L]; linarith
  have ap : 0 < A := by dsimp [A]; positivity
  obtain ⟨pp, capPos, markCap, levGross, levBeta⟩ := level_geometry hL hlevel
  have fPos : ∀ q ∈ xs, 0 ≤ eulerCharge q := fun q hq =>
    (show 0 ≤ log (q : ℝ) by linarith only [log_ge_one (ordinary q hq).1]).trans
      (charge_rounding (ordinary q hq).1).1
  have fCap : ∀ q ∈ xs, eulerCharge q ≤ (31 / 250 : ℝ) * L + EulerScoreLaw.delta := by
    intro q hq
    have qpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by have := (ordinary q hq).1; omega)
    have h := log_le_log qpos (ordinary q hq).2
    rw [log_exp] at h
    exact (charge_rounding (ordinary q hq).1).2.trans (add_le_add_left h _)
  have ht : scoreSum eulerCharge xs ≤ budget := scoreSum_le_budget (by dsimp [budget]; positivity) fPos env
  obtain ⟨capRow, scoreJoint, scoreCross, scoreSmall⟩ :=
    route_score_bounds ap (by positivity : 0 ≤ (31 / 250 : ℝ) * L + EulerScoreLaw.delta) fPos fCap ht route
  have xspos (q : ℕ) (hq : q ∈ xs) : 1 ≤ q := (by decide : 1 ≤ 3).trans (ordinary q hq).1
  have xpProd : 0 < (xs.prod : ℝ) := by exact_mod_cast LegendreP2.NestedGeometry.prod_pos xspos
  obtain ⟨mpos, cpos⟩ := factors_pos v pp xspos
  have mp : (0 : ℝ) < m := by exact_mod_cast mpos
  have cp : (0 : ℝ) < c := by exact_mod_cast cpos
  have ppR : (0 : ℝ) < p := by exact_mod_cast pp
  have hrowLog : log (m : ℝ) ≤ v.rowScore eulerCharge ∧
      v.rowScore eulerCharge ≤ (1 + EulerScoreLaw.delta) * log (m : ℝ) := by
    have h := log_prod_bounds (xs := v.pre ++ v.suf) fun q hq => (ordinary q (by
      rw [v.join]
      simp only [List.mem_append] at hq ⊢
      rcases hq with hq | hq
      · exact Or.inl (Or.inl hq)
      · exact Or.inr hq)).1
    simpa only [m, Pieces.rowScore, rowFactor, List.prod_append, scoreSum_append] using h
  have htotalLog := (log_prod_bounds (fun q hq => (ordinary q hq).1)).1
  have hproduct : (m : ℝ) * c = (p : ℝ) * xs.prod := product_of_parts v p
  have hlogProduct : log ((m : ℝ) * c) = log (p : ℝ) + log (xs.prod : ℝ) := by
    rw [hproduct, log_mul ppR.ne' xpProd.ne']
  have hlogColumn : log (c : ℝ) = log ((m : ℝ) * c) - log (m : ℝ) := by
    rw [log_mul mp.ne' cp.ne']
    ring
  have hlogTotal : log ((m : ℝ) * c) ≤ gross * L := by
    rw [hlogProduct]
    linarith only [htotalLog, ht, levGross]
  have hlogRow : log (m : ℝ) ≤ ScoreSieveDyadicBudget.rowCap * L := by
    have hb : EulerScoreLaw.delta ≤ (1 / 1000000 : ℝ) * L := by
      dsimp [L]
      norm_num
      linarith only [hL]
    have hr := hrowLog.1.trans capRow
    change log (m : ℝ) ≤ alpha * L + ((31 / 250 : ℝ) * L + EulerScoreLaw.delta) at hr
    norm_num at hr hb ⊢
    linarith only [hr, hb]
  have hlogRowArea : log ((m : ℝ) * c) + log (m : ℝ) ≤ (gross + 4 * alpha / 3) * L := by
    rw [hlogProduct]
    change v.rowScore eulerCharge + scoreSum eulerCharge xs ≤ budget + 4 * (alpha * L) / 3 at scoreJoint
    have hh : log (xs.prod : ℝ) + log (m : ℝ) ≤ budget + 4 * (alpha * L) / 3 := by
      linarith only [hrowLog.1, htotalLog, scoreJoint]
    calc
      _ ≤ log (p : ℝ) + (budget + 4 * (alpha * L) / 3) := by linarith only [hh]
      _ = (log (p : ℝ) + budget) + 4 * (alpha * L) / 3 := by ring
      _ ≤ (gross * L) + 4 * (alpha * L) / 3 := add_le_add_left levGross _
      _ = _ := by ring
  have hcrossPhysical (hc : A ≤ scoreSum eulerCharge xs) : physicalAlpha * L ≤ log (m : ℝ) := by
    have hr := (scoreCross hc).trans hrowLog.2
    have hcoef : (1 + EulerScoreLaw.delta) * physicalAlpha ≤ alpha := by norm_num
    have hm := mul_le_mul_of_nonneg_right hcoef lp.le
    apply le_of_mul_le_mul_left _ (by norm_num : 0 < 1 + EulerScoreLaw.delta)
    linarith only [hm, hr]
  have hcols : log (c : ℝ) ≤ columnCap * L ∧ log ((m : ℝ) * c) + log (c : ℝ) ≤ 2 * beta * L := by
    by_cases crossed : A ≤ scoreSum eulerCharge xs
    · have hl := hcrossPhysical crossed
      have h₁ := mul_le_mul_of_nonneg_right
        (show gross - physicalAlpha ≤ columnCap by norm_num) lp.le
      have h₂ := mul_le_mul_of_nonneg_right
        (show 2 * gross - physicalAlpha ≤ 2 * beta by norm_num) lp.le
      rw [hlogColumn]
      exact ⟨by linarith only [hlogTotal, hl, h₁], by linarith only [hlogTotal, hl, h₂]⟩
    · have hc : c = p := by simp [c, columnFactor, scoreSmall (lt_of_not_ge crossed)]
      rw [hc] at hlogProduct ⊢
      exact ⟨markCap, by rw [hlogProduct]; linarith only [htotalLog, ht, levBeta]⟩
  have ofLog {z a : ℝ} (hz : 0 < z) (h : log z ≤ a * log X) : z ≤ X ^ a := by
    apply (log_le_log_iff hz (rpow_pos_of_pos xp _)).mp
    rw [log_rpow xp]
    linarith only [h]
  have htotal : (m : ℝ) * c ≤ X ^ gross := ofLog (mul_pos mp cp) hlogTotal
  have hrow : (m : ℝ) ≤ X ^ ScoreSieveDyadicBudget.rowCap := ofLog mp hlogRow
  have hcolumn : (c : ℝ) ≤ X ^ columnCap := ofLog cp hcols.1
  have hareaRow : (m : ℝ) * c * m ≤ X ^ (gross + 4 * alpha / 3) := by
    apply ofLog (mul_pos (mul_pos mp cp) mp)
    rw [log_mul (mul_pos mp cp).ne' mp.ne']
    exact hlogRowArea
  have hareaColumn : (m : ℝ) * c * c ≤ (X ^ beta) ^ 2 := by
    rw [← rpow_mul_natCast xp.le, show beta * (2 : ℕ) = 2 * beta by ring]
    apply ofLog (mul_pos (mul_pos mp cp) cp)
    rw [log_mul (mul_pos mp cp).ne' cp.ne']
    exact hcols.2
  have hM : LegendreP2.FullScore.row k ≤ m := by
    have h : (((2 ^ k.1 : ℕ)) : ℝ) ≤ m := by exact_mod_cast rowBox.1
    simpa [LegendreP2.FullScore.row] using h
  have hN : LegendreP2.FullScore.col k ≤ c := by
    have h : (((2 ^ k.2 : ℕ)) : ℝ) ≤ c := by exact_mod_cast columnBox
    simpa [LegendreP2.FullScore.col] using h
  have hD : area k ≤ (m : ℝ) * c := by
    rw [area_eq]
    exact mul_le_mul hM hN (by unfold LegendreP2.FullScore.col; positivity) mp.le
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j hj
    rw [Finset.mem_singleton.mp hj]
    exact hD.trans htotal
  · intro j hj
    rw [Finset.mem_singleton.mp hj]
    exact hM.trans hrow
  · intro j hj
    rw [Finset.mem_singleton.mp hj]
    exact hN.trans hcolumn
  · intro j hj
    rw [Finset.mem_singleton.mp hj]
    exact (mul_le_mul hD hM (by unfold LegendreP2.FullScore.row; positivity)
      (mul_nonneg mp.le cp.le)).trans hareaRow
  · intro j hj
    rw [Finset.mem_singleton.mp hj]
    exact (mul_le_mul hD hN (by unfold LegendreP2.FullScore.col; positivity)
      (mul_nonneg mp.le cp.le)).trans hareaColumn
  · intro hc
    have hlow : X ^ physicalAlpha ≤ (m : ℝ) := by
      apply (log_le_log_iff (rpow_pos_of_pos xp _) mp).mp
      rw [log_rpow xp]
      simpa only [L, mul_comm] using hcrossPhysical hc
    have hup : (m : ℝ) ≤ 2 * LegendreP2.FullScore.row k := by
      have h : (m : ℝ) ≤ (((2 * 2 ^ k.1 : ℕ)) : ℝ) := by exact_mod_cast rowBox.2.le
      simpa [LegendreP2.FullScore.row] using h
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    simpa only [mul_comm] using hlow.trans hup

private theorem unchecked_charge_budget {X : ℝ} (hL : 1000 ≤ log X) {q : ℕ}
    (hq : 3 ≤ q) (hcap : (q : ℝ) ≤ exp ((31 / 250 : ℝ) * log X)) :
    2 * EulerScoreLaw.charge q < (base (log X) : ℤ) := by
  have lp : 0 < log X := by linarith
  have qp : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hqlog := log_le_log qp hcap
  rw [log_exp] at hqlog
  have hscore := (charge_rounding hq).2.trans (add_le_add_left hqlog EulerScoreLaw.delta)
  have hlo := (level_bounds (level := gross * log X) (by positivity)).1
  change gross * log X - EulerScoreLaw.delta < (base (log X) : ℝ) * EulerScoreLaw.delta at hlo
  have hδ : 0 < EulerScoreLaw.delta := by norm_num
  have hreal : 2 * (EulerScoreLaw.charge q : ℝ) < (base (log X) : ℝ) := by
    apply lt_of_mul_lt_mul_right _ hδ.le
    change EulerScoreLaw.delta * (EulerScoreLaw.charge q : ℝ) ≤ _ at hscore
    norm_num [EulerScoreLaw.delta, gross] at hscore hlo ⊢
    nlinarith only [hscore, hlo, hL]
  exact_mod_cast hreal

/-- Actual accepted words satisfy the strict quadratic envelope at every
position, including the unchecked first position of the ordinary lower sieve. -/
theorem accepted_envelope {X : ℝ} (hL : 1000 ≤ log X)
    {xs : List ℕ} {p cap : ℕ} {terminal : ℕ → ℤ} {checked : Bool}
    (level : ValidLevel X p cap) (mode : checked = false → p = 1)
    (ordinary : ∀ q ∈ xs, q ∈ primesBelow (exp ((31 / 250 : ℝ) * log X)))
    (choices : ∀ q ∈ xs, ∃ w > 0, (terminal q, w) ∈ EulerScoreLaw.law q)
    (ordered : xs.Pairwise fun a b => EulerScoreLaw.charge b ≤ EulerScoreLaw.charge a)
    (accept : accepted (fun s q => s - EulerScoreLaw.charge q) (fun s q => terminal q < s)
      (cap : ℤ) checked xs) :
    Envelope eulerCharge (EulerScoreLaw.delta * (cap : ℝ)) xs := by
  have primes := primesBelow_spec (exp ((31 / 250 : ℝ) * log X))
  have hcap : checked = false → cap = base (log X) := by
    intro h
    rcases level with lo | hi
    · exact lo.2
    · have hh := (mem_markedPrimes.mp hi.1).1
      rw [mode h] at hh
      exact (by norm_num at hh : False).elim
  have nonneg (q : ℕ) (_ : q ∈ xs) : 0 ≤ EulerScoreLaw.charge q := Int.natCast_nonneg _
  have cubic (q : ℕ) (hq : q ∈ xs) : 3 * EulerScoreLaw.charge q ≤ terminal q := by
    obtain ⟨w, hw, hmem⟩ := choices q hq
    exact EulerScoreLaw.terminal_support ((primes.complete q).mp (ordinary q hq)).2.1 hmem hw
  have first (q : ℕ) (qs : List ℕ) (hs : xs = q :: qs) (h : checked = false) :
      2 * EulerScoreLaw.charge q < (cap : ℤ) := by
    have hq : q ∈ xs := hs ▸ List.mem_cons_self
    obtain ⟨_, hq3, hqcap⟩ := (primes.complete q).mp (ordinary q hq)
    rw [hcap h]
    exact unchecked_charge_budget hL hq3 hqcap.le
  have h := ScoreSievePhysicalSupport.prefix_budget ordered nonneg cubic first accept
  exact envelope_scaledIntCharge (by norm_num) (budget := (cap : ℤ)) h

theorem of_euler_accepted_route {X : ℝ} (xp : 0 < X) (hL : 1000 ≤ log X)
    {xs : List ℕ} (v : Pieces xs) {p cap : ℕ} {terminal : ℕ → ℤ} {checked : Bool}
    (level : ValidLevel X p cap) (mode : checked = false → p = 1)
    (ordinary : ∀ q ∈ xs, q ∈ primesBelow (exp ((31 / 250 : ℝ) * log X)))
    (choices : ∀ q ∈ xs, ∃ w > 0, (terminal q, w) ∈ EulerScoreLaw.law q)
    (ordered : xs.Pairwise fun a b => EulerScoreLaw.charge b ≤ EulerScoreLaw.charge a)
    (accept : accepted (fun s q => s - EulerScoreLaw.charge q) (fun s q => terminal q < s)
      (cap : ℤ) checked xs)
    (route : Route eulerCharge (alpha * log X) (EulerScoreLaw.delta * (cap : ℝ)) v)
    (k : Cell)
    (rowBox : 2 ^ k.1 ≤ rowFactor v ∧ rowFactor v < 2 * 2 ^ k.1)
    (columnBox : 2 ^ k.2 ≤ columnFactor v p) :
    Footprint X {k} ∧
      (alpha * log X ≤ scoreSum eulerCharge xs → X ^ physicalAlpha / 2 ≤ LegendreP2.FullScore.row k) := by
  have primes := primesBelow_spec (exp ((31 / 250 : ℝ) * log X))
  apply of_euler_route xp hL v level (fun q hq => ?_)
    (accepted_envelope hL level mode ordinary choices ordered accept) route k rowBox columnBox
  have h := ((primes.complete q).mp (ordinary q hq)).2
  exact ⟨h.1, h.2.le⟩

theorem log2_box {m : ℕ} (hm : 0 < m) : 2 ^ m.log2 ≤ m ∧ m < 2 * 2 ^ m.log2 :=
  ⟨Nat.log2_self_le hm.ne', by simpa only [pow_succ', Nat.mul_comm] using (Nat.lt_log2_self (n := m))⟩

/-- An actual witness for each occupied cell certifies the finite footprint. -/
theorem footprint_of_cells {X : ℝ} {K : Finset Cell}
    (witness : ∀ k ∈ K, Footprint X {k}) : Footprint X K := by
  exact ⟨fun k hk => (witness k hk).total k (by simp),
    fun k hk => (witness k hk).rowCap k (by simp),
    fun k hk => (witness k hk).columnCap k (by simp),
    fun k hk => (witness k hk).rowArea k (by simp),
    fun k hk => (witness k hk).columnArea k (by simp)⟩

end

end OppermannP2.ScoreSievePhysicalFootprint
