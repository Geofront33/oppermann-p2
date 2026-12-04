import OppermannP2.Analytic.AdaptiveD9BandRounding

/-! A tight fallback for normalized exponents. No coverage assumption on a
caller-provided sparse registry is needed. -/

namespace OppermannP2.BrunBudget

set_option Elab.async false
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000

private def dyadicRoot : ℕ → ℕ → ℕ
  | 0,n => n
  | k+1,n => dyadicRoot k n.sqrt

private theorem dyadicRoot_bounds (k n : ℕ) :
    dyadicRoot k n^(2^k) ≤ n ∧ n < (dyadicRoot k n+1)^(2^k) := by
  induction k generalizing n with
  | zero => simp [dyadicRoot]
  | succ k ih =>
    obtain ⟨below,above⟩ := ih n.sqrt
    have low : (dyadicRoot k n.sqrt^(2^k))^2 ≤ n :=
      (pow_le_pow_left₀ (Nat.zero_le _) below 2).trans (Nat.sqrt_le' n)
    have high := (Nat.lt_succ_sqrt' n).trans_le
      (pow_le_pow_left₀ (Nat.zero_le _) (Nat.succ_le_of_lt above) 2)
    simpa only [dyadicRoot, pow_succ (2:ℕ) k, pow_mul] using And.intro low high

/-- The least upper word for (2^{e/32}) at the ledger's scale. -/
def exactPower32 (e : ℤ) : ℕ :=
  if e+1376 ≤ 0 then 1 else
    let target := 2^(e+1376).toNat
    let floor := dyadicRoot 5 target
    if floor^32=target then floor else floor+1

private theorem positive_exponent {e : ℤ} (positive : 0 ≤ e+1376) (w : ℕ) :
    PowerWord e 32 w ↔ 2^(e+1376).toNat ≤ w^32 := by
  by_cases nonnegative : 0 ≤ e
  · have exp : (e+1376).toNat=1376+e.toNat := by omega
    rw [PowerWord,ite_eq_left nonnegative,show unit^32=(2:ℕ)^1376 by rfl,←pow_add,exp]
  · have exp : (e+1376).toNat+(-e).toNat=1376 := by omega
    rw [PowerWord,ite_eq_right nonnegative,show unit^32=(2:ℕ)^1376 by rfl,←exp,pow_add]
    exact Nat.mul_le_mul_right_iff (Nat.two_pow_pos _)

theorem exactPower32_tight (e : ℤ) :
    let w := exactPower32 e
    0<w ∧ PowerWord e 32 w ∧ ¬PowerWord e 32 (w-1) := by
  dsimp only
  unfold exactPower32
  by_cases small : e+1376 ≤ 0
  · rw [ite_eq_left small]
    have neg : ¬0 ≤ e := by omega
    have range : 1376 ≤ (-e).toNat := by omega
    refine ⟨by decide,?_ ,?_⟩
    · unfold PowerWord
      rw [ite_eq_right neg,one_pow,one_mul,show unit^32=(2:ℕ)^1376 by rfl]
      exact Nat.pow_le_pow_right (by decide) range
    · unfold PowerWord
      rw [ite_eq_right neg]
      simp
  · rw [ite_eq_right small]
    obtain ⟨lo,hi⟩ := dyadicRoot_bounds 5 ((2:ℕ)^(e+1376).toNat)
    let floor := dyadicRoot 5 ((2:ℕ)^(e+1376).toNat)
    let w := if floor^32=(2:ℕ)^(e+1376).toNat then floor else floor+1
    change 0<w ∧ PowerWord e 32 w ∧ ¬PowerWord e 32 (w-1)
    unfold w
    split_ifs with eq
    · have np : floor≠0 := by
        intro h
        rw [h,zero_pow (by decide : 32≠0)] at eq
        exact (Nat.two_pow_pos (e+1376).toNat).ne' eq.symm
      have fp : 0 < floor := Nat.pos_of_ne_zero np
      rw [positive_exponent (by omega),positive_exponent (by omega)]
      refine ⟨fp,eq.ge,?_⟩
      rw [←eq]
      exact not_le_of_gt (pow_lt_pow_left₀ (by omega) (Nat.zero_le _) (by decide))
    · rw [positive_exponent (by omega),positive_exponent (by omega),Nat.add_sub_cancel]
      exact ⟨by omega,hi.le,not_le_of_gt (lt_of_le_of_ne lo eq)⟩

theorem exactPower32_envelope (e : ℤ) :
    WordEnvelope (exactPower32 e) ((unit:ℝ)*binaryPower ((e:ℝ)/32)) 1 := by
  have tight := exactPower32_tight e
  exact PowerWord.tight_envelope (by decide) tight.1 tight.2.1 tight.2.2

/-- Read the shared table when the lookup succeeds. The fallback computes
the same least upper word from the exponent. -/
def preciseRegistryWord (entries : Array PowerEntry) (lookup : ℤ → ℕ) (m : ℤ) : ℕ :=
  match entries[lookup m]? with
  | some item => if item.exponent=m then item.upper else exactPower32 m
  | none => exactPower32 m

theorem preciseRegistryWord_envelope {entries : Array PowerEntry} (checked : checkTightPowerRegistry entries=true)
    (lookup : ℤ → ℕ) (m : ℤ) :
    WordEnvelope (preciseRegistryWord entries lookup m) ((unit:ℝ)*binaryPower ((m:ℝ)/32)) 1 := by
  unfold preciseRegistryWord
  split
  · rename_i item found
    split
    · rename_i same
      have located : entries[lookup m]?=some ⟨m,item.upper⟩ := by rw [found,←same]
      exact tightPower_of_registry checked located
    · exact exactPower32_envelope m
  · exact exactPower32_envelope m

theorem preciseRegistryWord_sound {entries : Array PowerEntry} (checked : checkTightPowerRegistry entries=true)
    (lookup : ℤ → ℕ) (m : ℤ) : PowerWord m 32 (preciseRegistryWord entries lookup m) := by
  have env := preciseRegistryWord_envelope checked lookup m
  apply PowerWord.of_value (by decide)
  apply (le_div_iff₀ (by positivity : (0:ℝ)<unit)).mpr
  simpa only [mul_comm,Nat.cast_ofNat] using env.below

/-- A sparse exponent bank packed at its actual normalized addresses. A
zero lane selects the exact fallback. -/
def packedPowerAt (tape bits i : ℕ) : ℕ := (tape >>> (bits*i)) % 2^bits

def PackedPowerCondition (tape bits : ℕ) (lo : ℤ) (i : ℕ) : Prop :=
  let w := packedPowerAt tape bits i
  w=0 ∨ (PowerWord (lo+i) 32 w ∧ ¬PowerWord (lo+i) 32 (w-1))

instance (tape bits : ℕ) (lo : ℤ) (i : ℕ) : Decidable (PackedPowerCondition tape bits lo i) := by
  unfold PackedPowerCondition
  infer_instance

def packedPowerWord (tape bits count : ℕ) (lo m : ℤ) : ℕ :=
  let i := (m-lo).toNat
  if lo ≤ m ∧ i<count then
    let w := packedPowerAt tape bits i
    if w=0 then exactPower32 m else w
  else exactPower32 m

theorem packedPowerWord_envelope {tape bits count : ℕ} {lo : ℤ}
    (checked : ∀ i : Fin count, PackedPowerCondition tape bits lo i.val) (m : ℤ) :
    WordEnvelope (packedPowerWord tape bits count lo m) ((unit:ℝ)*binaryPower ((m:ℝ)/32)) 1 := by
  let i := (m-lo).toNat
  let w := packedPowerAt tape bits i
  change WordEnvelope (if lo ≤ m ∧ i < count then if w = 0 then exactPower32 m else w else exactPower32 m) _ _
  split_ifs with fit zero
  · exact exactPower32_envelope m
  · have address : lo+(i:ℤ)=m := by unfold i; omega
    have proof : w=0 ∨ (PowerWord (lo+i) 32 w ∧ ¬PowerWord (lo+i) 32 (w-1)) := checked ⟨i,fit.2⟩
    rw [address] at proof
    obtain ⟨upper,least⟩ := proof.resolve_left zero
    exact PowerWord.tight_envelope (by decide) (Nat.pos_of_ne_zero zero) upper least
  · exact exactPower32_envelope m

theorem packedPowerWord_sound {tape bits count : ℕ} {lo : ℤ}
    (checked : ∀ i : Fin count, PackedPowerCondition tape bits lo i.val) (m : ℤ) :
    PowerWord m 32 (packedPowerWord tape bits count lo m) := by
  have env := packedPowerWord_envelope checked m
  apply PowerWord.of_value (by decide)
  apply (le_div_iff₀ (by positivity : (0:ℝ)<unit)).mpr
  simpa only [mul_comm,Nat.cast_ofNat] using env.below

#print axioms exactPower32_tight
#print axioms exactPower32_envelope
#print axioms preciseRegistryWord_envelope
#print axioms preciseRegistryWord_sound
#print axioms packedPowerWord_envelope
#print axioms packedPowerWord_sound

end OppermannP2.BrunBudget
