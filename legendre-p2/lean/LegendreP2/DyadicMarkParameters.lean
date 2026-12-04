module

public import LegendreP2.DyadicMarkedReadout
public import LegendreP2.DyadicMassRounding

@[expose] public section

namespace LegendreP2.DyadicBlockMachine
open Finset Real BlockSieve Rosser
noncomputable section

private theorem whole_set {lo hi : ℕ} (start : 4<lo) (ord : lo≤hi) :
    prefixPrimes hi \ prefixPrimes lo = DyadicPrimeMass.block lo hi := by
  ext p
  simp only [mem_sdiff,cutoff_prefix,DyadicMass.mem_primesBelow,DyadicPrimeMass.mem_block start ord,
    DyadicPrimeMass.boundary]
  constructor
  · rintro ⟨⟨pr,r⟩,ex⟩
    exact ⟨pr,le_of_not_gt (fun h=>ex ⟨pr,h⟩),r⟩
  · rintro ⟨pr,l,r⟩;exact ⟨⟨pr,r⟩,fun h=>l.not_gt h.2⟩

def weightNum (Y lo : ℕ) := Elementary.up (S*(Y-lo)) Y

/-- The main-term mass and pointwise coefficient in the rectangular sieve
are the rounded values for the actual marked primes. -/
theorem marked_caps (theta : DyadicPrimeMass.Theta4) {lo hi Y : ℕ}
    (ord : lo<hi) (span : hi≤lo+4) (cut : 26≤69*lo/400) (endpt : hi≤Y) :
    (∀p∈prefixPrimes hi \ prefixPrimes lo, |markWeight Y p|≤(weightNum Y lo:ℝ)/S) ∧
    (∑p∈prefixPrimes hi \ prefixPrimes lo,markWeight Y p/p)≤
        (DyadicPrimeMass.weightedUpper S lo hi Y:ℝ)/S := by
  have m:=whole_set (by omega : 4<lo) ord.le
  rw [m]
  have yp : 0<(Y:ℝ):=by exact_mod_cast (show 0<Y by omega)
  have sp : 0<(S:ℝ):=by norm_num [S]
  have scores (p : ℕ) (hp : p∈DyadicPrimeMass.block lo hi) :
      (lo:ℝ)≤DoubleMark.score p ∧ DoubleMark.score p≤Y := by
    obtain ⟨pr,l,r⟩:=(DyadicPrimeMass.mem_block (by omega) ord.le).mp hp
    have non:=Nat.cast_pos (α:=ℝ).mpr pr.pos
    have low:=(Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) non).mpr l
    have high:=(Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) non).mpr r.le
    unfold DoubleMark.score
    constructor <;> linarith only [low,high,(Nat.cast_le.mpr endpt : (hi:ℝ)≤Y)]
  have weight : ∀p∈DyadicPrimeMass.block lo hi, markWeight Y p=((Y:ℝ)-DoubleMark.score p)/Y := by
    intro p hp;unfold markWeight;rw [max_eq_right (sub_nonneg.mpr (scores p hp).2)]
  constructor
  · intro p hp
    rw [weight p hp,abs_of_nonneg (div_nonneg (sub_nonneg.mpr (scores p hp).2) yp.le)]
    have round:=coeff_up (S*(Y-lo)) Y (by omega)
    push_cast [Nat.cast_sub (ord.le.trans endpt)] at round
    unfold weightNum
    apply (le_div_iff₀ sp).mpr
    apply le_trans _ round
    rw [div_mul_eq_mul_div,mul_comm ((Y:ℝ)-DoubleMark.score p)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_left (scores p hp).1 _) sp.le) yp.le
  · have wh (p : ℕ) (hp : p∈DyadicPrimeMass.block lo hi) :
        markWeight Y p=1-Real.log p/Real.log (DyadicPrimeMass.boundary Y) := by
      rw [weight p hp,DyadicPrimeMass.boundary_log,DoubleMark.score,Real.logb]
      have lp := Real.log_pos (by norm_num : (1:ℝ)<2)
      field_simp
    have bound:=DyadicPrimeMass.rounded_weighted theta (by decide : 0<S) ord span cut endpt
    rw [sum_congr rfl (fun (p:ℕ) (hp:p∈DyadicPrimeMass.block lo hi)=>congrArg (fun w : ℝ=>w/(p:ℝ)) (wh p hp))]
    exact (le_div_iff₀ sp).mpr ((mul_comm ..).le.trans bound)

end
end LegendreP2.DyadicBlockMachine
