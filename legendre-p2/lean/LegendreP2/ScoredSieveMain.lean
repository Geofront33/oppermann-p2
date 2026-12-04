module

public import LegendreP2.ScoredSieveMarkMass
public import LegendreP2.ScoredSieveThresholds
public import LegendreP2.ScoredSieveMaxima

@[expose] public section

namespace LegendreP2.ScoredSieve.Design
open Rosser.Groups NestedConclusion Real Finset
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 30000

def gain (minus : ℕ) : ℕ := (Q-minus)*(375-263)/125
def loss (plus : ℕ→ℕ) : ℕ := ∑k∈range 1024,Elementary.up (massNum k*(Q+plus k)) Q
def net (minus : ℕ) (plus : ℕ→ℕ) := gain minus-loss plus

private theorem frac_gain {minus : ℕ} (ok : minus≤Q) :
    frac (gain minus)≤(3-(NestedModel.b:ℝ))*(1-frac minus) := by
  have f:=(rounded ((Q-minus)*(375-263)) 125 (by decide)).1
  simp only [show 375-263=112 by decide,Nat.cast_mul,Nat.cast_sub ok,Nat.cast_ofNat] at f
  unfold frac
  apply (div_le_iff₀ Q_pos).mpr
  calc
    _ ≤ (((Q:ℝ)-minus)*112)/125 := f
    _ = _ := by norm_num [NestedModel.b];field_simp [Q_pos.ne']

/-- The lower sieve contributes the gain; the sum over marked primes costs at most the loss.
This comparison still records the signed difference when its value is negative. -/
theorem main_lower_bound {C : ℝ} (hd : Cutpoints.Dusart56 C) {n lo hi : ℕ}
    (hL : 2500≤L n) (enc : enclosing n lo hi) {minus : ℕ} {plus : ℕ→ℕ} (ok : minus≤Q)
    (base : ∀j,(lo-1)*Gnum/U≤j → j≤hi*Gnum/U → relative (ordinary n hi) false j≤frac minus)
    (marks : ∀k<1024,∀j,(lo-1)*raw (right k)/U≤j → j≤hi*raw (left k)/U →
      relative (ordinary n hi) true j≤frac (plus k)) :
    frac (gain minus) - frac (loss plus) ≤ main n hi := by
  classical
  have lp : 0<L n := by linarith
  let V:=BlockSieve.V (sieving n)
  let M:=Rosser.Groups.model (ordinary n hi)
  have vp : 0<V:=BlockSieve.V_pos (fun p h=>(Nat.mem_primesBelow.mp h).2)
  have de := density_eq (prime_cap enc)
  have bc : 0≤3-(NestedModel.b:ℝ) := by norm_num [NestedModel.b]
  have baseLev := base_window lp.le enc
  have low := base _ baseLev.1 baseLev.2
  simp only [relative,error,dir,Rosser.Groups.read,Bool.false_eq_true,if_false,neg_one_mul,de] at low
  have low' : (1-frac minus)*V≤M.lower (baseLevel n) := by
    have t := (div_le_iff₀ vp).mp low
    change -(M.lower (baseLevel n)-V)≤frac minus*V at t
    linarith
  have credit : frac (gain minus)*V≤(3-(NestedModel.b:ℝ))*M.lower (baseLevel n) := calc
    _ ≤ (3-(NestedModel.b:ℝ))*(1-frac minus)*V := mul_le_mul_of_nonneg_right (frac_gain ok) vp.le
    _ = _ := mul_assoc ..
    _ ≤ _ := mul_le_mul_of_nonneg_left low' bc
  have cell (p : ℕ) (hp : p∈marked n) := cover (marked_time lp hp).1 (marked_time lp hp).2
  let assign (p : ℕ) := if hp : p∈marked n then (cell p hp).choose else 0
  have spec (p : ℕ) (h : p∈marked n) : assign p<1024 ∧
      scale (left (assign p))≤time n p ∧ time n p<scale (right (assign p)) := by
    simpa only [assign,dif_pos h] using (cell p h).choose_spec
  let P (k : ℕ):=(marked n).filter (fun p=>assign p=k)
  have member (k p : ℕ) (hp : p∈P k) : p∈marked n := (mem_filter.mp hp).1
  have loc (k p : ℕ) (hp : p∈P k) : scale (left k)≤time n p ∧ time n p≤scale (right k) := by
    have h:=spec p (member k p hp)
    rw [(mem_filter.mp hp).2] at h
    exact ⟨h.2.1,h.2.2.le⟩
  have debit (k : ℕ) (hk : k<1024) :
      (∑p∈P k,charge n p*M.upper (markLevel n p))≤frac (Elementary.up (massNum k*(Q+plus k)) Q)*V := by
    have add : frac (Q+plus k)=1+frac (plus k) := by unfold frac;rw [Nat.cast_add,add_div,div_self Q_pos.ne']
    have pos : 0≤frac (Q+plus k) := div_nonneg (Nat.cast_nonneg _) Q_pos.le
    have each (p : ℕ) (hm : p∈P k) : M.upper (markLevel n p)≤frac (Q+plus k)*V := by
      have w:=mark_window lp.le enc hk (loc k p hm)
      have rawh:=marks k hk _ w.1 w.2
      simp only [relative,error,dir,Rosser.Groups.read,if_true,one_mul,de] at rawh
      have bound:=(div_le_iff₀ vp).mp rawh
      change M.upper (markLevel n p)-V≤frac (plus k)*V at bound
      rw [add];linarith
    calc
      _ ≤ ∑p∈P k,charge n p*(frac (Q+plus k)*V) :=
        sum_le_sum (fun p hp=>mul_le_mul_of_nonneg_left (each p hp) (charge_nonneg lp (member k p hp)))
      _ = (∑p∈P k,charge n p)*(frac (Q+plus k)*V) := by rw [sum_mul]
      _ ≤ frac (massNum k)*(frac (Q+plus k)*V) :=
        mul_le_mul_of_nonneg_right (mass_bin hd hL hk (P k) (member k) (loc k)) (mul_nonneg pos vp.le)
      _ ≤ _ := by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (frac_mul_up _ _) vp.le
  have maps : ∀p∈marked n,assign p∈range 1024 := fun p hp=> mem_range.mpr (spec p hp).1
  have debits := sum_le_sum (s:=range 1024) (fun k hk=>debit k (mem_range.mp hk))
  simp only [P,Finset.sum_fiberwise_of_maps_to maps] at debits
  have total : ∑p∈marked n,charge n p*M.upper (markLevel n p)≤frac (loss plus)*V := by
    apply debits.trans_eq
    simp only [←sum_mul,frac,loss,Nat.cast_sum,sum_div]
  apply (le_div_iff₀ vp).mpr
  change _ ≤ (3-(NestedModel.b:ℝ))*M.lower (baseLevel n)-∑p∈marked n,charge n p*M.upper (markLevel n p)
  rw [sub_mul]
  exact sub_le_sub credit total

private theorem frac_net {minus : ℕ} {plus : ℕ→ℕ} (active : 0 < net minus plus) :
    frac (net minus plus) = frac (gain minus) - frac (loss plus) := by
  simp only [net,frac,Nat.cast_sub (Nat.sub_pos_iff_lt.mp active).le,sub_div]

private theorem published_margin {v : ℕ} (margin : 630*Q<100000*v) : (0.0063:ℝ)<frac v := by
  apply (lt_div_iff₀ Q_pos).mpr
  have cast : (630:ℝ)*Q<100000*v := by exact_mod_cast margin
  linarith only [cast]

theorem main_gt_of_slab {C : ℝ} (hd : Cutpoints.Dusart56 C) {n lo hi : ℕ}
    (hL : 2500≤L n) (enc : enclosing n lo hi) {minus : ℕ} {plus : ℕ→ℕ} (ok : minus≤Q)
    (base : ∀j,(lo-1)*Gnum/U≤j → j≤hi*Gnum/U → relative (ordinary n hi) false j≤frac minus)
    (marks : ∀k<1024,∀j,(lo-1)*raw (right k)/U≤j → j≤hi*raw (left k)/U →
      relative (ordinary n hi) true j≤frac (plus k))
    (margin : 630*Q<100000*net minus plus) : 0.0063<main n hi := by
  have active : 0 < net minus plus := by omega
  exact (published_margin margin).trans_le ((frac_net active).le.trans (main_lower_bound hd hL enc ok base marks))

private theorem left_mono : Monotone left := by
  intro a b h
  unfold left
  split_ifs with ha hb
  · gcongr
  · have mid : U+512*((TAU-U)/512) ≤ TAU := by decide
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha) _).trans (mid.trans (Nat.le_add_right ..))
  · omega
  · gcongr

private theorem raw_anti : Antitone raw := by
  intro i j h
  exact min_le_min (Nat.sub_le_sub_left h _) (Nat.sub_le_sub_left (Nat.mul_le_mul_left 2 h) _)

/-- A maximum over an entire group covers every marked cell in it. Only the number of
maxima changes with the group width; the 1024 masses and their individual roundings are retained. -/
theorem main_from_grouped_maxima {C : ℝ} (hd : Cutpoints.Dusart56 C) (bt : DusartReduction.ButheTheta2)
    (theta : DyadicPrimeMass.Theta4) {n lo hi : ℕ} (hL : 2500≤L n) (enc : enclosing n lo hi)
    {w : VectorWords.Words} (done_ : Model.run hi=some w) (cap : hi≤8192)
    {minus width count : ℕ} {plus : ℕ→ℕ} (ok : minus≤Q) (hw : 0<width) (cover : 1024≤count*width)
    (base : Model.maxOK w.lower ((lo-1)*Gnum/U) (hi*Gnum/U) minus=true)
    (groups : ∀g<count,Model.maxOK w.upper ((lo-1)*raw (right (width*g+(width-1)))/U)
      (hi*raw (left (width*g))/U) (plus g)=true)
    (active : 0<net minus (fun k=>plus (k/width))) :
    frac (net minus (fun k=>plus (k/width))) ≤ main n hi := by
  rw [frac_net active]
  apply main_lower_bound hd hL enc ok
  · intro j lower upper
    exact Model.normalized_le (b:=false) bt theta done_ cap base lower upper _
  · intro k hk j lower upper
    have groupLt := (Nat.div_lt_iff_lt_mul hw).mpr (hk.trans_le cover)
    have split := Nat.mod_add_div k width
    have remLt := Nat.mod_lt k hw
    have first : width*(k/width) ≤ k := by omega
    have last : k ≤ width*(k/width)+(width-1) := by omega
    have rightBound := raw_anti (left_mono (Nat.succ_le_succ last))
    have leftBound := raw_anti (left_mono first)
    apply Model.normalized_le (b:=true) bt theta done_ cap (groups _ groupLt) _ _ _
    · exact (Nat.div_le_div_right (Nat.mul_le_mul_left (lo-1) rightBound)).trans lower
    · exact upper.trans (Nat.div_le_div_right (Nat.mul_le_mul_left hi leftBound))

/-- The original one-cell windows all use the same grouped comparison with width one. -/
theorem main_gt_of_maxima {C : ℝ} (hd : Cutpoints.Dusart56 C) (bt : DusartReduction.ButheTheta2)
    (theta : DyadicPrimeMass.Theta4) {n lo hi : ℕ} (hL : 2500≤L n) (enc : enclosing n lo hi)
    {w : VectorWords.Words} (done_ : Model.run hi=some w) (cap : hi≤8192)
    {minus : ℕ} {plus : ℕ→ℕ} (ok : minus≤Q)
    (base : Model.maxOK (w.side false) ((lo-1)*Gnum/U) (hi*Gnum/U) minus=true)
    (marks : ∀k<1024,Model.maxOK (w.side true) ((lo-1)*raw (right k)/U) (hi*raw (left k)/U) (plus k)=true)
    (margin : 630*Q<100000*net minus plus) : 0.0063<main n hi := by
  have active : 0<net minus plus := by omega
  have lower := main_from_grouped_maxima hd bt theta hL enc done_ cap ok
    (width:=1) (count:=1024) (plus:=plus) (by decide) (by decide) base
    (by simpa [VectorWords.Words.side] using marks) (by simpa using active)
  exact (published_margin margin).trans_le (by simpa using lower)

end
end LegendreP2.ScoredSieve.Design
