module

public import LegendreP2.SimdWordBounds
public import LegendreP2.SimdMin

@[expose] public section

namespace LegendreP2.FiniteSieve.SimdWords

theorem word_le_of_digits {a b : ℕ} (small : ∀i,digit a i≤digit b i) : a≤b := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases zero : b=0
    · subst b
      have h : a=0 := ext_digits (fun i=>by
        have d:=small i
        simpa only [digit,Nat.zero_shiftRight,Nat.zero_mod,Nat.le_zero] using d)
      omega
    have rest : a/radix≤b/radix := ih _ (Nat.div_lt_self (by omega) (by decide)) (by
      intro i;simpa only [←digit_succ] using small (i+1))
    have head : a%radix≤b%radix := by simpa only [digit_zero] using small 0
    simpa only [Nat.mod_add_div] using Nat.add_le_add head (Nat.mul_le_mul_left radix rest)

theorem digit_sub_noborrow {a b : ℕ} (small : ∀i,digit b i≤digit a i) (i : ℕ) :
    digit (a-b) i=digit a i-digit b i := by
  induction i generalizing a b with
  | _ =>
    have head : b%radix≤a%radix := by simpa only [digit_zero] using small 0
    have tail (j : ℕ) : digit (b/radix) j≤digit (a/radix) j := by
      simpa only [←digit_succ] using small (j+1)
    have rest:=word_le_of_digits tail
    have g:=Nat.mul_le_mul_left radix rest
    have decomp : a-b=(a%radix-b%radix)+radix*(a/radix-b/radix) := by
      rw [Nat.mul_sub]
      have x:=Nat.mod_add_div a radix
      have y:=Nat.mod_add_div b radix
      omega
    have fit : a%radix-b%radix<radix := (Nat.sub_le ..).trans_lt (Nat.mod_lt _ (by decide))
    first
    | rw [digit_zero,digit_zero,digit_zero,decomp,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt fit]
    | rename_i j ih
      rw [digit_succ,digit_succ,digit_succ,decomp,Nat.add_mul_div_left _ _ (by decide : 0<radix),
        Nat.div_eq_of_lt fit,Nat.zero_add,ih tail]

/-- The two 158-bit guards imply that adding the sign bit and subtracting
the comparison word cannot carry or borrow between lanes. -/
def min158 (K a b : ℕ) : Option ℕ :=
  if !(fits K 158 a && fits K 158 b) then none else
    let d:=(splat K (2^158)+a)-b
    let flags:=extract K d 158 1
    some (a ^^^ ((a ^^^ b) &&& (flags*(radix-1))))

theorem min158_eq (K a b : ℕ) : min158 K a b=guardedMin K a b := by
  unfold min158 guardedMin
  split
  · rfl
  · rename_i ok
    have good : fits K 158 a=true ∧ fits K 158 b=true := by simpa using ok
    obtain ⟨aSmall,aZero⟩:=(fits_iff (by decide : 158≤width)).mp good.1
    obtain ⟨bSmall,bZero⟩:=(fits_iff (by decide : 158≤width)).mp good.2
    have aFits : fits K 159 a=true := (fits_iff (by decide)).mpr
      ⟨fun i hi=>(aSmall i hi).trans (by decide),aZero⟩
    have bFits : fits K 159 b=true := (fits_iff (by decide)).mpr
      ⟨fun i hi=>(bSmall i hi).trans (by decide),bZero⟩
    let base:=splat K (2^158)
    have baseFits : fits K 159 base=true := splat_fits K (2^158) 159 (by decide) (by decide)
    have digitBase (i : ℕ) : digit base i=if i<K then 2^158 else 0 := digit_splat _ _ _ (by decide)
    have total (i : ℕ) : digit (base+a) i=digit base i+digit a i := by
      apply digit_add
      intro j _
      rw [digitBase]
      split
      · rename_i h
        have cap:=aSmall j h
        change _<2^160
        omega
      · rename_i h
        rw [aZero _ (by omega),Nat.zero_add];decide
    have enough (i : ℕ) : digit b i≤digit (base+a) i := by
      rw [total,digitBase]
      split
      · rename_i h;have cap:=bSmall i h;omega
      · rename_i h;rw [bZero _ (by omega)];omega
    have diffFits : fits K 159 (base+a-b)=true := by
      apply (fits_iff (by decide)).mpr
      constructor
      · intro i hi
        rw [digit_sub_noborrow enough,total,digitBase,if_pos hi]
        have cap:=aSmall i hi
        omega
      · intro i hi
        rw [digit_sub_noborrow enough,total,digitBase,if_neg (by omega),aZero i hi,Nat.zero_add,Nat.zero_sub]
    have addOk : checkedAdd K base a=some (base+a) := by simp [checkedAdd,baseFits,aFits]
    have subOk : checkedSub K (base+a) b=some (base+a-b) := by
      simp [checkedSub,Nat.sub_add_cancel (word_le_of_digits enough),diffFits,bFits]
    let pick (d : ℕ) := a ^^^ ((a ^^^ b) &&& ((extract K d 158 1)*(radix-1)))
    change some (pick (base+a-b)) = (checkedAdd K base a).bind (fun t => (checkedSub K t b).bind (fun d => some (pick d)))
    rw [addOk]
    simp only [Option.bind_some]
    rw [subOk]
    rfl

end LegendreP2.FiniteSieve.SimdWords
