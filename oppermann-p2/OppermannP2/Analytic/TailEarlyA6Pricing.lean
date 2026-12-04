import OppermannP2.Analytic.TailEarlyActual
import OppermannP2.Analytic.TailFloor
import LegendreP2.FullScoreBoxPrice

/-! The early mask price with arbitrary actual endpoints.
Adapted from LegendreP2.FullScoreBoxPrice (Apache-2.0). -/

namespace OppermannP2.TailEarlyA6Pricing

open Finset Real LegendreP2 FullScore FullScore.Masks Comparison Bilinear
noncomputable section

def primeCost (L : ℝ) : ℝ := 1.5001+0.062*L

theorem box_price {X u v : ℝ} {flag : Bool} (w : Axes X flag) {M N os lev : ℕ}
    {t : MaskTerm} (priced : Priced w t os lev)
    (hM : 0<M) (hN : 0<N) (hX : 1≤X) (hL : 2490≤log X)
    (cap : (M:ℝ)*N≤X^(11/20:ℝ)) (hu : X/2≤u ∧ u≤2*X) (hv : X/2≤v ∧ v≤2*X)
    (z : w.Z≤⌈exp (0.124*log X)⌉₊) (j : w.J≤⌊(11/20:ℝ)*log X/(log 2/4)⌋₊)
    (a b : ℕ→ℂ) (ha : ∀m∈Ico M (2*M),‖a m‖≤1) (hb : ∀l∈Ico N (2*N),‖b l‖≤1) :
    ‖boxValue t a b M N u v‖≤((primeCost (log X))^os*(comparisons (log X))^lev)*priceScale X M N := by
  let O:=primeCost (log X)
  let J:=comparisons (log X)
  let E:=priceScale X M N
  let K (m l : ℕ) : ℂ:=remainder u v ((m:ℝ)*l)
  have O1 : 1≤O:=by unfold O primeCost;linarith
  have J1 : 1≤J:=by
    have lg:=log_nonneg (show 1≤4*log X by linarith)
    unfold J comparisons;linarith
  have E0 : 0≤E:=by
    have s : 0≤boxScale X ((M:ℝ)*N) (min M N:ℕ) (max M N:ℕ) :=
      (sqrt_nonneg _).trans (le_max_left ..)
    dsimp only [E,priceScale]
    have lp : 0≤log X:=by linarith
    positivity
  have floor_ : Bounded (Ico M (2*M)) (Ico N (2*N)) K E :=
    TailFloor.floor_rectangle hM hN hX hL cap hu hv
  obtain ⟨oc,jc,limits⟩:=priced
  have j' : w.J ≤ TailEarlyActual.lowerRank (log X) := j
  have z' : w.Z ≤ ⌈TailEarlyActual.zCut (log X)⌉₊ := by
    rwa [show TailEarlyActual.zCut (log X)=exp (0.124*log X) by
      unfold TailEarlyActual.zCut;congr 1;ring]
  have costs (c) (mem : c∈t.cuts) : c.formula.cost ≤ (if c.order then O else J) := by
    have lim:=limits c mem
    cases branch : c.order
    · simp only [branch,Bool.false_eq_true,if_false] at lim ⊢
      exact c.formula_cost.trans (TailEarlyActual.early_level_cut_cost hL (by omega))
    · simp only [branch,if_true] at lim ⊢
      exact c.formula_cost.trans (TailEarlyActual.early_ordinary_cut_cost hL (by omega))
  have bill:=transport_masks t.cuts (Ico M (2*M)) (Ico N (2*N)) E0
    (zero_le_one.trans O1) (zero_le_one.trans J1) floor_ costs
    (fun m=>a m*t.row m) (fun l=>b l*t.col l)
    (fun m hm=>(norm_mul ..).le.trans (mul_le_one₀ (ha m hm) (norm_nonneg _) (t.rowBound m)))
    (fun l hl=>(norm_mul ..).le.trans (mul_le_one₀ (hb l hl) (norm_nonneg _) (t.colBound l)))
  have eq : boxValue t a b M N u v =
      ∑m∈Ico M (2*M),∑l∈Ico N (2*N),
        a m*t.row m*(b l*t.col l)*(tests t.cuts m l*K m l) := by
    unfold boxValue MaskTerm.value K
    apply sum_congr rfl;intro m _
    apply sum_congr rfl;intro l _
    ring
  rw [eq]
  apply bill.trans
  apply mul_le_mul_of_nonneg_right _ E0
  rw [←List.countP_eq_length_filter] at oc jc
  exact mul_le_mul (pow_le_pow_right₀ O1 oc) (pow_le_pow_right₀ J1 jc) (by positivity) (by positivity)

private theorem norm_list {ts : List Masks.MaskTerm} {f : Masks.MaskTerm→ℂ} {x : ℝ}
    (h : ∀t∈ts,‖f t‖≤x) : ‖(ts.map f).sum‖≤ts.length*x := by
  induction ts with
  | nil=>simp
  | cons t ts ih=>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add_one]
    have r:=ih (fun a ha=>h a (List.mem_cons_of_mem _ ha))
    exact (norm_add_le ..).trans (by linarith only [r,h t List.mem_cons_self])

theorem short_long_box {X u v : ℝ} {flag : Bool} (w : Axes X flag) (A : ℝ) {M N : ℕ}
    (hM : 0<M) (hN : 0<N) (hX : 1≤X) (hL : 2490≤log X)
    (cap : (M:ℝ)*N≤X^(11/20:ℝ)) (hu : X/2≤u ∧ u≤2*X) (hv : X/2≤v ∧ v≤2*X)
    (z : w.Z≤⌈exp (0.124*log X)⌉₊) (j : w.J≤⌊(11/20:ℝ)*log X/(log 2/4)⌋₊)
    (a b : ℕ→ℂ) (ha : ∀m∈Ico M (2*M),‖a m‖≤1) (hb : ∀l∈Ico N (2*N),‖b l‖≤1) :
    ‖boxValue (shortTerm w A) a b M N u v‖≤comparisons (log X)*priceScale X M N ∧
    ‖((longTerms w A).map (fun t=>boxValue t a b M N u v)).sum‖≤
      12*((primeCost (log X))^2*(comparisons (log X))^3*priceScale X M N) := by
  constructor
  · simpa using box_price w (short_priced w A) hM hN hX hL cap hu hv z j a b ha hb
  · have h (t) (ht : t∈longTerms w A):=box_price w (long_priced w A t ht) hM hN hX hL cap hu hv z j a b ha hb
    simpa only [long_length,Nat.cast_ofNat] using norm_list h

end
end OppermannP2.TailEarlyA6Pricing
