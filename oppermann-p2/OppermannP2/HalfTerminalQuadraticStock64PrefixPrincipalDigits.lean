import OppermannP2.HalfTerminalQuadraticStock64PrefixPrincipalScan

/-! Decode the signed coefficient totals recovered by the packed scan. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open Finset
open private weighted score_bounds coeff coeff_cast coeff_le signedCoeff scanPrincipal_eq from
  OppermannP2.HalfTerminalQuadraticStock64PrefixPrincipalScan

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 700000

private theorem readChunk {hard : Bool} {packed count total : ℕ} (fits : count ≤ prefixPrincipalCount)
    (total_eq : total = ∑ j ∈ range count, prefixPrincipalWeight j)
    (checked : scanPrincipal hard 0 count = packed)
    (small : 2^81 * total < PackedPrincipal.radix) (i : Fin 99) :
    (PackedPrincipal.digit packed i.val:ℤ)-(principalBias:ℤ)*total =
      ∑ j ∈ range count, signedCoeff hard (principalScore j) (prefixPoint i (principalScore j)) *
        (prefixPrincipalWeight j:ℤ) := by
  subst total
  let C := fun q j => signedCoeff hard (principalScore j) (prefixPoint (Fin.ofNat 99 q) (principalScore j))
  have packedSpec : packed = PackedPrincipal.pack 99 (fun q => ∑ j ∈ range count,
      prefixPrincipalWeight j * (C q j+principalBias).toNat) := by
    have spec := scanPrincipal_eq hard 0 count ((Nat.zero_add count).le.trans fits)
    have move (q : ℕ) : (∑ j ∈ range count, weighted hard (Fin.ofNat 99 q) (0+j)) =
        ∑ j ∈ range count, prefixPrincipalWeight j * (C q j+principalBias).toNat := by
      apply sum_congr rfl
      intro j _
      rw [Nat.zero_add]
      rfl
    exact (checked.symm.trans spec).trans (congrArg (PackedPrincipal.pack 99) (funext move))
  have bounded (q : ℕ) (_ : q < 99) (j : ℕ) (used : j < count) :
      (C q j+principalBias).toNat ≤ 2^81 := coeff_le hard (Fin.ofNat 99 q) (score_bounds (used.trans_le fits)).2
  have positive (j : ℕ) (used : j < count) : 0 ≤ C i.val j+principalBias := by
    have casted := coeff_cast hard (Fin.ofNat 99 i.val) (score_bounds (used.trans_le fits)).2
    exact casted ▸ Int.natCast_nonneg _
  have decoded := PackedPrincipal.digit_weighted_signed (m:=count) (limit:=2^81)
    (weight:=prefixPrincipalWeight) (coeff:=C) (bias:=(principalBias:ℤ)) i.isLt bounded positive small packedSpec
  have sameRow : Fin.ofNat 99 i.val = i := by apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt
  let rowValue := fun r : Fin 99 => ∑ j ∈ range count,
    signedCoeff hard (principalScore j) (prefixPoint r (principalScore j))*(prefixPrincipalWeight j:ℤ)
  have castWeight : ((∑ j ∈ range count, prefixPrincipalWeight j : ℕ):ℤ) =
      ∑ j ∈ range count, (prefixPrincipalWeight j:ℤ) := Nat.cast_sum _ _
  exact (congrArg (fun w : ℤ => (PackedPrincipal.digit packed i.val:ℤ)-principalBias*w) castWeight).trans
    (decoded.trans (congrArg rowValue sameRow))

theorem principalDigit_eq {hard : Bool} {packed : ℕ} (checked : scanPrincipal hard 0 prefixPrincipalCount = packed)
    (small : 2^81 * prefixPrincipalWeightSum < PackedPrincipal.radix) (i : Fin 99) :
    (PackedPrincipal.digit packed i.val:ℤ)-(principalBias:ℤ)*prefixPrincipalWeightSum =
      if hard then prefixPrincipalA i principalChoice else prefixPrincipalB i principalChoice := by
  have typed := readChunk (count:=prefixPrincipalCount) (total:=prefixPrincipalWeightSum) (Nat.le_refl _)
    rfl checked small i
  cases hard <;> exact typed

#print axioms principalDigit_eq

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
