module

public import LegendreP2.JointMediumSound
public import LegendreP2.JointRowConclusion
public import LegendreP2.JointFeeReadout
public import LegendreP2.BuchstabFineEndpoints

@[expose] public section

namespace LegendreP2.Joint.Packed
open Finset FiniteSieve FiniteTriangle Greaves Cutpoints
noncomputable section
set_option maxRecDepth 16000

private theorem base_set : base=(2^16:ℕ).primesBelow := by
  change (BuchstabTwoCut.Fine.cut (128*16)).primesBelow=_
  rw [BuchstabTwoCut.Fine.cut_bit]

theorem base_at_score {l n : ℕ} (lower : 4096≤l) (upper : l≤25600)
    (aligned : l%4=0) (h : 2^l≤(n+1)^128) :
    -((-(SimdWords.digit Joint25600.Hard7.output.b ((25600-l)/4):ℤ)):ℝ)≤(Grid.Q:ℝ)/H n*(∑m∈Richert.rough n (2^16:ℕ),g n m) := by
  have al : 4*((25600-l)/4)=25600-l := by omega
  have sound:=Joint25600.base_sound lower h (N:=448) (by decide)
  change Sound Grid.Q n (l+639) base _ at sound
  rw [base_set] at sound
  have rd:=base_readout sound
  have decode {t : Table} {u : FiniteSieve.Packed.Pair} (ag : Simd.Agrees Simd.words 6559 (strideTable 4 t) u) (x : ℕ) (hx : x≤6559) :
      t.neg (4*x)= -(SimdWords.digit u.b x:ℤ) := (ag x hx).2
  let t:=Joint25600.baseTable 25600 448
  let u:=Joint25600.Hard7.output
  have state:=decode (t:=t) (u:=u) Joint25600.hard_agree ((25600-l)/4) (by omega)
  have readZero (tb : Table) (e : ℕ) : (slice tb e).neg 0=tb.neg e := rfl
  have atZero : (Joint25600.baseTable l 448).neg 0=t.neg (25600-l) := calc
    _ = (slice t (25600-l)).neg 0 := congrArg (fun tb : Table=>tb.neg 0) (Joint25600.hard_slice upper 448)
    _ = _ := readZero t (25600-l)
  have eq : (Joint25600.baseTable l 448).neg 0= -(SimdWords.digit Joint25600.Hard7.output.b ((25600-l)/4):ℤ) :=
    atZero.trans ((congrArg t.neg al.symm).trans state)
  simpa only [Int.cast_neg] using (congrArg (fun v : ℤ=> -(v:ℝ)) eq).ge.trans rd

/-- A permitted marked-prime grid address may be chosen separately at every score.
In particular a shorter row can use several different addresses in the same master table. -/
theorem local_of_state {s : State} {l h n p i x : ℕ}
    (lower : 20000≤l) (order : l≤h) (upper : l≤E) (rTop : h≤25664)
    (state : StateSound n l i s) (pr : p.Prime) (z : 2^16≤p)
    (last : (p:ℝ)<edge (h-336:ℕ)) (valid : i≤96) (lev : level i≤smallScore p)
    (first : smallScore p+1+(E-l)≤4*x) (end_ : 4*x≤smallScore p+4+(25664-h)) :
    (p:ℝ)*((Grid.Q:ℝ)/H n)*localFee n (2^16) p (2*h:ℕ) (h-336:ℕ)/(h-336:ℕ)≤
      Elementary.up (view s.up₀ x).toNat (h-336) := by
  let k:=smallScore p
  have ktop : k<h-336 := (BuchstabTwoCut.score_lt_edge pr).mpr last
  have bot : 2048≤k := by
    by_contra! lt
    have neg:=(BuchstabTwoCut.score_lt_edge pr).mp lt
    change (p:ℝ)<(2:ℝ)^((2048:ℝ)/128) at neg
    rw [show (2048:ℝ)/128=(16:ℕ) by norm_num,Real.rpow_natCast] at neg
    exact neg.not_ge (by exact_mod_cast z)
  have edgek : edge k≤p := le_of_not_gt (mt (BuchstabTwoCut.score_lt_edge pr).mpr (lt_irrefl k))
  have realk : (k:ℝ)≤score p := (in_bucket_score (bucket_mem.mpr
    ⟨pr,edgek,(BuchstabTwoCut.score_lt_edge pr).mp (Nat.lt_succ_self k)⟩)).1
  change k+1+(E-l)≤4*x at first
  change 4*x≤k+4+(25664-h) at end_
  have left : E-l≤4*x := by omega
  have cl : Cell l i p x := by
    refine ⟨pr.pos,?_,left,?_,?_⟩
    · unfold count;omega
    · exact (Nat.lt_log2_self (n:=p^128)).le.trans (Nat.pow_le_pow_right (by decide) (show k+1≤4*x-(E-l) by omega))
    · intro q hq
      have lt:=(Nat.lt_ceil.mp (Nat.mem_primesBelow.mp hq).1)
      have below : (q:ℝ)<p := lt.trans_le (le_of_not_gt (mt (BuchstabTwoCut.score_lt_edge pr).mpr (not_lt.mpr lev)))
      exact (Nat.coprime_primes pr (Nat.mem_primesBelow.mp hq).2).mpr (by exact ne_of_gt (by exact_mod_cast below))
  have ss:=state p x 0 cl (by decide) (by simpa using (show level i≤4*x by omega)) true
  change (1:ℝ)*jointMass Grid.Q n p base (medium i) (charge i) (amount 0 x)≤(view s.up₀ x:ℝ) at ss
  rw [one_mul,base_set] at ss
  have JY : (2*h:ℕ)-(2*((h-336:ℕ)):ℝ)=rebate := by
    apply sub_eq_iff_eq_add.mpr
    exact_mod_cast (show 2*h=rebate+2*(h-336:ℕ) by unfold rebate;omega)
  have ky : (k:ℝ)≤(h-336:ℕ) := by exact_mod_cast ktop.le
  have space : 2*(level i:ℝ)≤(2*h:ℕ)-((h-336:ℕ):ℝ) := by
    have il : level i≤6400 := by unfold level;split_ifs <;> omega
    apply le_sub_iff_add_le.mpr
    exact_mod_cast (show 2*level i+(h-336:ℕ)≤2*h by omega)
  have pa : ((h-336:ℕ):ℝ)-k≤amount 0 x := by
    have t : ((h-336:ℕ):ℤ)-(k:ℤ)≤amount 0 x := by
      dsimp [amount,intercept,Y,rebate,E]
      omega
    exact_mod_cast t
  have rough : (2*h:ℕ)-(2*((h-336:ℕ)):ℝ)≤score (2^16:ℕ) := by
    rw [JY,score,Nat.cast_pow,Nat.cast_ofNat]
    rw [Real.logb_pow];norm_num only [Nat.cast_ofNat,Real.logb_self_eq_one (show (1:ℝ)<2 by norm_num)]
  have priceBound:=fee_of_joint_bound (a:=amount 0 x) (v:=level i) (by decide : 0<2^16)
    (show 0<(h-336:ℕ) by omega)
    rough realk ky space pa (B:=medium i) (w:=charge i) (fun q hq=>by
      have b:=(bucket_mem.mp hq)
      have below : (q:ℝ)<p := b.2.2.trans_le (le_of_not_gt (mt (BuchstabTwoCut.score_lt_edge pr).mpr (not_lt.mpr lev)))
      exact ⟨b.1,by exact_mod_cast below,(in_bucket_score hq).2,JY ▸ (charge_bounds hq).2.1⟩) ss
  exact priceBound

theorem local_at_score {C : ℝ} (hd : Dusart56 C) {l h n p i x : ℕ}
    (lower : 20000≤l) (order : l≤h) (upper : l≤E) (rTop : h≤25664)
    (window : 2^l≤(n+1)^128) (pr : p.Prime) (z : 2^16≤p)
    (last : (p:ℝ)<edge (h-336:ℕ)) (valid : i≤96) (lev : level i≤smallScore p)
    (first : smallScore p+1+(E-l)≤4*x) (end_ : 4*x≤smallScore p+4+(25664-h)) :
    (p:ℝ)*((Grid.Q:ℝ)/H n)*localFee n (2^16) p (2*h:ℕ) (h-336:ℕ)/(h-336:ℕ)≤
      Elementary.up (view (snapshot i).up₀ x).toNat (h-336) := by
  exact local_of_state lower order upper rTop (all_stages hd (by omega) upper window i valid).2
    pr z last valid lev first end_

end
end LegendreP2.Joint.Packed
