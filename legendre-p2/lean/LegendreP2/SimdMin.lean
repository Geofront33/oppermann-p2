module

public import LegendreP2.SimdWords

@[expose] public section

namespace LegendreP2.FiniteSieve.SimdWords

def marker : ℕ := 2^158

/-- Extract bit 158 of every field to the lowest bit of the same field. -/
def flags (len x : ℕ) : ℕ := extract len x 158 1

private theorem digit_xor' (a b i : ℕ) : digit (a ^^^ b) i=digit a i ^^^ digit b i := by
  simp only [digit,radix,Nat.shiftRight_xor_distrib,Nat.xor_mod_two_pow]

private theorem flags_eq (len x i : ℕ) (hi : i<len) :
    digit (flags len x) i = (digit x i / marker)%2 := by
  exact extract_get hi (by decide : 158+1 ≤ width) x

/-- A full-width mask from every comparison bit, used to select the smaller lane. -/
def selectMin (len a b d : ℕ) : ℕ :=
  a ^^^ ((a ^^^ b) &&& (flags len d * (radix-1)))

private theorem selectMin_get (len a b d : ℕ)
    (ha : ∀ i<len, digit a i<marker) (hb : ∀ i<len, digit b i<marker)
    (hd : ∀ i<len, digit d i=marker+digit a i-digit b i) {i : ℕ} (hi : i<len) :
    digit (selectMin len a b d) i=min (digit a i) (digit b i) := by
  have ht : ∀ (j : ℕ), j ≤ i → digit (flags len d) j * (radix-1) < radix := by
    intro j hj
    rw [flags_eq _ _ _ (lt_of_le_of_lt hj hi)]
    have h := Nat.mod_lt (digit d j / marker) (by decide : 0<2)
    rcases (by omega : digit d j / marker % 2=0 ∨ digit d j / marker % 2=1) with h|h <;> rw [h] <;> simp [radix,width]
  rw [selectMin,digit_xor',digit_and,digit_mul ht,flags_eq _ _ _ hi,hd _ hi]
  have hp : 0<marker := by decide
  have h1 := ha i hi
  have h2 := hb i hi
  by_cases cmp : digit b i ≤ digit a i
  · have dv : (marker+digit a i-digit b i)/marker=1 := by
      apply (Nat.div_eq_iff hp).2
      omega
    rw [dv,show 1%2=1 by decide,one_mul,radix,Nat.and_two_pow_sub_one_eq_mod]
    change digit a i ^^^ (digit (a ^^^ b) i % radix) = _
    rw [Nat.mod_eq_of_lt (digit_lt (a ^^^ b) i),digit_xor',←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,min_eq_right cmp]
  · have dv : (marker+digit a i-digit b i)/marker=0 := Nat.div_eq_of_lt (by omega)
    rw [dv]; simp [min_eq_left (by omega : digit a i≤digit b i)]

/-- Compare all active 158-bit fields in parallel. The extra bit records the sign
of each guarded difference. -/
def guardedMin (K a b : ℕ) : Option ℕ := do
  if !(fits K 158 a && fits K 158 b) then none else
    let t ← checkedAdd K (splat K marker) a
    let d ← checkedSub K t b
    return selectMin K a b d

theorem guardedMin_get {K a b w : ℕ} (h : guardedMin K a b = some w) {i : ℕ} (hi : i<K) :
    digit w i = min (digit a i) (digit b i) := by
  unfold guardedMin at h
  split at h
  · contradiction
  rename_i ok
  have hab : fits K 158 a = true ∧ fits K 158 b = true := by simpa using ok
  cases ea : checkedAdd K (splat K marker) a with
  | none => simp [ea] at h
  | some t =>
    cases es : checkedSub K t b with
    | none => simp [ea,es] at h
    | some d =>
      simp [ea,es] at h
      subst w
      apply selectMin_get K a b d (fun j _ => fits_bound (by decide) hab.1 j)
        (fun j _ => fits_bound (by decide) hab.2 j) _ hi
      intro j hj
      rw [(checkedSub_get es j).2,checkedAdd_get ea j,digit_splat _ _ _ (by decide),if_pos hj]

end LegendreP2.FiniteSieve.SimdWords
