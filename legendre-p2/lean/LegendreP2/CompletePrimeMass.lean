module

public import LegendreP2.CompletePrimeCounts
public import LegendreP2.PreSieveModel
public meta import LegendreP2.CompletePrimes

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.CompletePrimes
open Finset

def recip (p : ℕ) := (1000000000+p-1)/p

def massWord : ℕ → ℕ → ℕ → ℕ
  | 0,a,m => if m.testBit 0 then recip a else 0
  | k+1,a,m => if m=0 then 0 else
      massWord k a (m%2^(2^k)) + massWord k (a+2^k) (m >>> 2^k)

theorem massWord_spec (k a m : ℕ) : massWord k a m =
    ∑ i ∈ range (2^k), if m.testBit i then recip (a+i) else 0 := by
  induction k generalizing a m with
  | zero => simp [massWord]
  | succ k ih =>
    rw [massWord]
    split_ifs with hm
    · simp [hm]
    · rw [ih,ih,pow_succ,Nat.mul_two,sum_range_add]
      congr 1
      · apply sum_congr rfl
        intro i hi
        simp only [Nat.testBit_mod_two_pow,mem_range.mp hi,decide_true,Bool.true_and]
      · apply sum_congr rfl
        intro i _
        simp [Nat.add_assoc]

theorem recip_sum (t : ℕ) (ht : t ≤ limit) :
    ∑ p ∈ primeSet t, recip p = massWord 22 0 (bits%2^t) := by
  rw [massWord_spec,primeSet,Finset.sum_filter]
  simp only [Nat.zero_add]
  change _ = ∑ p ∈ range limit, if (bits%2^t).testBit p then recip p else 0
  apply sum_subset_zero_on_sdiff (range_mono ht)
  · intro p hp
    simp only [mem_sdiff,mem_range] at hp
    simp [hp.2]
  · intro p hp
    simp [mem_range.mp hp]

theorem combine {a k m l r v : ℕ}
    (h0 : m ≠ 0) (hl : massWord k a (m%2^(2^k))=l)
    (hr : massWord k (a+2^k) (m >>> 2^k)=r) (hv : l+r=v) : massWord (k+1) a m = v := by
  rw [massWord,if_neg h0,hl,hr,hv]

open Lean Elab Command Meta in
private partial def checkMass (a k m : ℕ) : TermElabM (ℕ × Expr) := do
  let n := Name.str (Name.str ``massWord "checked") s!"a{a}k{k}"
  let (v,proof) ← if k ≤ 11 || m=0 then do
    let v := massWord k a m
    pure (v,←mkEqRefl (mkNatLit v))
  else do
    let w := 2^(k-1)
    let (l,hl) ← checkMass a (k-1) (m%2^w)
    let (r,hr) ← checkMass (a+w) (k-1) (m >>> w)
    let v := l+r
    let positive ← mkDecideProof (←mkAppM ``Ne #[mkNatLit m,mkNatLit 0])
    pure (v,mkAppN (mkConst ``combine) #[mkNatLit a,mkNatLit (k-1),mkNatLit m,mkNatLit l,
      mkNatLit r,mkNatLit v,positive,hl,hr,←mkEqRefl (mkNatLit v)])
  let type ← mkEq (mkApp3 (mkConst ``massWord) (mkNatLit k) (mkNatLit a) (mkNatLit m)) (mkNatLit v)
  addDecl (.thmDecl {name := n,type,value := proof,levelParams := []})
  return (v,mkConst n)

open Lean Elab Command in
elab "checkSmallReciprocalSum%" : command => liftTermElabM do
  let _ ← checkMass 0 22 (bits%2^smallLimit)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
checkSmallReciprocalSum%

theorem from_mass {m v : ℕ} (hm : bits%2^smallLimit=m) (hc : massWord 22 0 m=v) :
    ∑ p ∈ primeSet smallLimit, recip p = v :=
  (recip_sum smallLimit (by decide +kernel)).trans ((congrArg (massWord 22 0) hm).trans hc)

open Lean Meta Elab Term in
elab "smallReciprocalIdentity%" : term => do
  let n := Name.str (Name.str ``massWord "checked") "a0k22"
  let info ← getConstInfo n
  let some (_,lhs,v) := info.type.eq? | throwError "expected a reciprocal-sum equality"
  let m := lhs.getAppArgs[2]!
  pure (mkAppN (mkConst ``from_mass) #[m,v,←mkEqRefl m,mkConst n])

theorem small_reciprocal_sum : ∑ p ∈ primeSet smallLimit, recip p = 2969716956 := smallReciprocalIdentity%

theorem reciprocal_upper :
    (∑ p ∈ primeSet smallLimit, (p:ℝ)⁻¹) ≤ 2969716956/1000000000 := by
  have term (p : ℕ) (hp : p ∈ primeSet smallLimit) : (p:ℝ)⁻¹ ≤ (recip p:ℝ)/1000000000 := by
    have hP := ((primeSet_spec (by decide +kernel : smallLimit ≤ limit) p).mp hp).2
    have hi : 1000000000 ≤ recip p *p := by
      rw [Nat.mul_comm]
      exact (ceilDiv_le_iff_le_mul hP.pos).mp (le_refl (1000000000 ⌈/⌉ p))
    have hr : (1000000000:ℝ) ≤ (recip p:ℝ)*p := by exact_mod_cast hi
    apply (le_div_iff₀ (by norm_num)).mpr
    convert (div_le_iff₀ (by exact_mod_cast hP.pos : (0:ℝ) < p)).mpr hr using 1
    ring
  have h := sum_le_sum term
  rw [←sum_div, ←Nat.cast_sum, small_reciprocal_sum] at h
  exact h

private theorem log15_lower : (2.708:ℝ) < Real.log 15 := by
  apply (Real.lt_log_iff_exp_lt (by norm_num)).mpr
  rw [show (2.708:ℝ) = 3-0.292 by norm_num, Real.exp_sub]
  apply (div_lt_iff₀ (Real.exp_pos _)).mpr
  have lower := Real.sum_le_exp_of_nonneg (x:=0.292) (by norm_num) 5
  norm_num [sum_range_succ] at lower
  have up : Real.exp 3 ≤ (2.7182818286:ℝ)^3 := by
    rw [show Real.exp 3=Real.exp 1^3 by simp]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le _
  linarith only [up,lower]

/-- A single instance of the stated Dusart hypothesis, plus the completely
enumerated prime set, itself bounds the otherwise unspecified constant. -/
theorem dusart_constant {C : ℝ} (hd : Cutpoints.Dusart56 C) : C < 0.262 := by
  have hfloor : ⌊Real.exp 15⌋₊ = 3269017 := Nat.floor_eq_iff (Real.exp_pos _).le |>.mpr
    ⟨exp15_endpoint.1.le,by exact_mod_cast exp15_endpoint.2⟩
  have hc := (abs_le.mp (hd (Real.exp 15) (by linarith only [exp15_endpoint.1]))).1
  rw [Real.log_exp,hfloor] at hc
  have hsum : Cutpoints.cumulative 3269017 = ∑ p ∈ primeSet smallLimit, (p:ℝ)⁻¹ := by
    unfold Cutpoints.cumulative primeSet
    rw [sum_filter]
    apply sum_congr rfl
    intro p hp
    have hb : p < limit := (mem_range.mp hp).trans_le (by decide +kernel : smallLimit ≤ limit)
    have hx := bits_spec hb
    by_cases hP : p.Prime
    · simp [Cutpoints.term,hP,hx.mpr hP]
    · have hn : bits.testBit p = false := by simpa using mt hx.mp hP
      simp [Cutpoints.term,hP,hn]
  linarith only [hc,hsum,reciprocal_upper,log15_lower]

end LegendreP2.CompletePrimes
