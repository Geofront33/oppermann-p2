module

public import LegendreP2.GreavesWeight
public import LegendreP2.FiniteMargins

@[expose] public section

namespace LegendreP2.Greaves
open Finset Real FiniteTriangle FiniteSieve
noncomputable section

def level (stop : ℕ) := 2*stop
def yscore (stop milli : ℕ) := (milli*level stop+500)/1000
def lambda (stop milli : ℕ) := 3*yscore stop milli-level stop
def squares (Q lo hi bits : ℕ) :=
  let saving := (lo+127)/128 - (level hi+383)/384
  Elementary.up (2*Q) (2^bits-1) + Elementary.up (4*Q) (2^min 50 saving)

def baseDebit (t : Table) (hi milli : ℕ) :=
  -ceilZ (t.neg 0*(lambda hi milli)) (yscore hi milli)
def squareDebit (Q lo hi bits milli : ℕ) :=
  ceilZ ((lambda hi milli:ℤ)*squares Q lo hi bits) (yscore hi milli)
def output (Q : ℕ) (t : Table) (lo hi bits milli : ℕ) (marks : ℤ) :=
  baseDebit t hi milli - marks - squareDebit Q lo hi bits milli

/-- Small exact integer checks connecting each row's program-specific clipped
power of two to the geometric square-factor allowance in FiniteRow. -/
def geometryOK (r : FiniteMargins.SoftRow) : Bool :=
  let (a,b,z,y,_) := r
  decide (4096≤a ∧ a≤b ∧ 1≤z ∧ 0<yscore b y ∧ level b≤3*yscore b y ∧
    level b≤2*yscore b y+128*z ∧
    spanSquareCost Grid.Q (2^z) a (b-8) ≤ squares Grid.Q a b z)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem geometry_all : FiniteMargins.soft.all geometryOK = true := by decide +kernel

private theorem score_height {n b : ℕ} (hn : 1≤n) (hi : (n+1)^128≤2^b) :
    score (n^2+2*n:ℕ) ≤ level b := by
  have up : ((n:ℝ)+1)^128 ≤ (2:ℝ)^b := by exact_mod_cast hi
  have h := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by positivity) up
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
  have np : 0<((n^2+2*n:ℕ):ℝ) := by exact_mod_cast (by nlinarith : 0<n^2+2*n)
  have top : ((n^2+2*n:ℕ):ℝ) ≤ ((n:ℝ)+1)^2 := by push_cast; nlinarith
  have c := Real.logb_le_logb_of_le (b:=2) (by norm_num) np top
  rw [Real.logb_pow] at c
  unfold score level
  push_cast at c h ⊢
  linarith only [c,h]

set_option maxHeartbeats 1600000 in
/-- All actual row parameters and both non-mark debits are certified.
The remaining datum for a row is its mark bound on the true prime charges. -/
theorem of_output {a b bits milli printed n top : ℕ} (row : (a,b,bits,milli,printed)∈FiniteMargins.soft)
    (lo : 2^a≤(n+1)^128) (hi : (n+1)^128≤2^b) {t : Table}
    (hard : Sound Grid.Q n top (2^bits).primesBelow t) {marks : ℤ}
    (mark : (Grid.Q:ℝ)/H n*(∑m∈Richert.rough n (2^bits),
      g n m*deductions ((level b:ℝ)-2*yscore b milli) (yscore b milli) m)/(yscore b milli) ≤ marks)
    (checked : 0<output Grid.Q t a b bits milli marks) : InSquare n := by
  have c := (List.all_eq_true.mp geometry_all) _ row
  simp only [geometryOK,decide_eq_true_eq] at c
  obtain ⟨ha,hab,hbits,hY,hJ,hV,hcost⟩ := c
  clear row
  have hn : 1≤n := by
    by_contra! h
    have hn0 : n=0 := by omega
    rw [hn0] at lo
    have htwo := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤a by omega)
    simp at lo; omega
  have zz : 2≤2^bits := by simpa using Nat.pow_le_pow_right (by decide : 0<2) hbits
  have br := base_readout hard
  have scale : 0<(Grid.Q:ℝ)/H n := div_pos (by norm_num [Grid.Q]) (by unfold H; linarith only [Nat.cast_nonneg (α:=ℝ) n])
  have y : 0<(yscore b milli:ℝ) := by exact_mod_cast hY
  have lam : (lambda b milli:ℝ)=3*(yscore b milli:ℝ)-(level b:ℝ) := by
    unfold lambda; rw [Nat.cast_sub hJ]; push_cast; rfl
  have lpos : 0≤3*(yscore b milli:ℝ)-(level b:ℝ) := by rw [←lam]; exact Nat.cast_nonneg _
  have cube := spanSquareCost_sound (Q:=Grid.Q) (e:=b-8) ha zz lo
    (show (n+1)^128≤2^(b-8+8) by simpa [Nat.sub_add_cancel (by omega : 8≤b)] using hi)
  have cu : (spanSquareCost Grid.Q (2^bits) a (b-8):ℝ) ≤ squares Grid.Q a b bits :=
    by exact_mod_cast hcost
  have root := cube.trans cu
  have up := ceilZ_bound ((lambda b milli:ℤ)*squares Grid.Q a b bits) hY
  have down := ceilZ_bound (t.neg 0*(lambda b milli)) hY
  push_cast only [Int.cast_mul,Int.cast_natCast] at up down
  have net : 0 < -(ceilZ (t.neg 0*(lambda b milli)) (yscore b milli):ℝ)-marks
      -(ceilZ ((lambda b milli:ℤ)*squares Grid.Q a b bits) (yscore b milli):ℝ) := by
    exact_mod_cast checked
  have factor : 0≤(lambda b milli:ℝ)/(yscore b milli) := div_nonneg (Nat.cast_nonneg _) y.le
  have first := mul_le_mul_of_nonneg_right br factor
  have last := mul_le_mul_of_nonneg_right root factor
  refine inSquare_of_deductions (n:=n) (z:=((2^bits:ℕ):ℝ)) (J:=level b) (Y:=yscore b milli) hn
    (by exact_mod_cast (by omega : 1<2^bits)) y.le lpos ?_ (score_height hn hi) ?_
  · unfold score
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.logb_pow,Real.logb_self_eq_one (by norm_num)]
    exact_mod_cast (by omega : (level b : ℤ)-2*(yscore b milli :ℤ)≤128*((bits:ℤ)*1))
  · apply lt_of_mul_lt_mul_left (a:=((Grid.Q:ℝ)/H n)/(yscore b milli)) _
      (div_nonneg scale.le y.le)
    rw [←lam]
    push_cast only [Nat.cast_pow,Nat.cast_ofNat] at first last mark ⊢
    ring_nf at first last up down mark net ⊢
    linarith only [first,last,up,down,mark,net]

end
end LegendreP2.Greaves
