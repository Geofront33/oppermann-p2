import DiscreteFeeChord
import Mathlib.Tactic.NormNum

/-! On these four chords the lower quadratic is decreasing up to the
right endpoint. The right endpoint therefore pays the entire chord. -/

namespace OppermannP2.FiniteFeeChord

private theorem reserve_at_right {reserve : ℕ → ℤ} {D i : ℕ} {error first last : ℤ}
    (width : 0 < D) (errorNonnegative : 0 ≤ error)
    (curvature : ∀ j, j+2 ≤ D → reserve (j+2)-2*reserve (j+1)+reserve j ≤ error)
    (start : first ≤ reserve 0) (finish : last ≤ reserve D)
    (slope : error*(D:ℤ)^2 ≤ 2*(first-last)) (inside : i ≤ D) : last ≤ reserve i := by
  have chord := upper_chord (f:=fun j => -reserve j) (error:=error)
    (fun j live => by have bound := curvature j live; omega) inside
  have leftNonnegative : 0 ≤ (D:ℤ)-i := by omega
  have startScaled := mul_le_mul_of_nonneg_left start (show 0 ≤ 2*((D:ℤ)-i) by positivity)
  have finishScaled := mul_le_mul_of_nonneg_left finish (show 0 ≤ 2*(i:ℤ) by positivity)
  have factor : 0 ≤ error*(D:ℤ) := mul_nonneg errorNonnegative (by positivity)
  have height : (i:ℤ) ≤ D := by exact_mod_cast inside
  have drift : 0 ≤ 2*(first-last)-error*(D:ℤ)*i := by
    have bound := mul_le_mul_of_nonneg_left height factor
    nlinarith only [slope,bound]
  have remainder := mul_nonneg leftNonnegative drift
  have scaled : 2*(D:ℤ)*last ≤ 2*(D:ℤ)*reserve i := by
    nlinarith only [chord,startScaled,finishScaled,remainder]
  exact le_of_mul_le_mul_left scaled (show 0 < 2*(D:ℤ) by positivity)

private theorem funded_chord {reserve : ℕ → ℤ} {left D i : ℕ} {scale error first last target : ℤ}
    (scalePositive : 0 < scale) (width : 0 < D) (errorNonnegative : 0 ≤ error)
    (curvature : ∀ j, left ≤ j → j+2 ≤ left+D →
      reserve (j+2)-2*reserve (j+1)+reserve j ≤ error*scale)
    (start : first*scale ≤ reserve left) (finish : last*scale ≤ reserve (left+D))
    (slope : error*(D:ℤ)^2 ≤ 2*(first-last)) (paid : target ≤ last)
    (lower : left ≤ i) (upper : i ≤ left+D) : target*scale ≤ reserve i := by
  have shifted := reserve_at_right (reserve:=fun j => reserve (left+j)) (D:=D) (i:=i-left)
    (error:=error*scale) (first:=first*scale) (last:=last*scale) width
    (mul_nonneg errorNonnegative scalePositive.le)
    (fun j live => by simpa only [Nat.add_assoc] using curvature (left+j) (by omega) (by omega))
    (by simpa only [Nat.add_zero] using start) finish
    (by have paid := mul_le_mul_of_nonneg_right slope scalePositive.le; nlinarith only [paid]) (by omega)
  have address : left+(i-left)=i := by omega
  rw [address] at shifted
  exact (mul_le_mul_of_nonneg_right paid scalePositive.le).trans shifted

/-- The four sets of endpoint and curvature inequalities from the common
zero-trim quote column imply the same reserve at every one of the 420 rows. -/
theorem reserve_through_800 {r0 r1 r2 r3 : ℕ → ℤ} {scale : ℤ}
    (scalePositive : 0 < scale)
    (c0 : ∀ j, 0 ≤ j → j+2 ≤ 104 → r0 (j+2)-2*r0 (j+1)+r0 j ≤ 2208241318*scale)
    (c1 : ∀ j, 104 ≤ j → j+2 ≤ 209 → r1 (j+2)-2*r1 (j+1)+r1 j ≤ 1897341034*scale)
    (c2 : ∀ j, 209 ≤ j → j+2 ≤ 314 → r2 (j+2)-2*r2 (j+1)+r2 j ≤ 1644954931*scale)
    (c3 : ∀ j, 314 ≤ j → j+2 ≤ 419 → r3 (j+2)-2*r3 (j+1)+r3 j ≤ 1447380606*scale)
    (a0 : 61179545100283*scale ≤ r0 0) (b0 : 45145312332891*scale ≤ r0 104)
    (a1 : 45195448588633*scale ≤ r1 104) (b1 : 29779533086206*scale ≤ r1 209)
    (a2 : 29814748120892*scale ≤ r2 209) (b2 : 15103451904683*scale ≤ r2 314)
    (a3 : 15127382255650*scale ≤ r3 314) (b3 : 1052458901887*scale ≤ r3 419)
    {i : ℕ} (inside : i ≤ 419) :
    20555837*(37792+32*(i:ℤ))*scale ≤
      (if i ≤ 104 then r0 i else if i ≤ 209 then r1 i else if i ≤ 314 then r2 i else r3 i) := by
  have smaller : 37792+32*(i:ℤ) ≤ 51200 := by omega
  apply ((mul_le_mul_of_nonneg_left smaller (by norm_num : (0:ℤ) ≤ 20555837))
    |> fun bound => mul_le_mul_of_nonneg_right bound scalePositive.le).trans
  split_ifs with h0 h1 h2
  · exact funded_chord (left:=0) (D:=104) scalePositive (by decide) (by norm_num)
      c0 a0 b0 (by norm_num) (by norm_num) (by omega) h0
  · exact funded_chord (left:=104) (D:=105) scalePositive (by decide) (by norm_num)
      c1 a1 b1 (by norm_num) (by norm_num) (by omega) h1
  · exact funded_chord (left:=209) (D:=105) scalePositive (by decide) (by norm_num)
      c2 a2 b2 (by norm_num) (by norm_num) (by omega) h2
  · exact funded_chord (left:=314) (D:=105) scalePositive (by decide) (by norm_num)
      c3 a3 b3 (by norm_num) (by norm_num) (by omega) inside

#print axioms reserve_through_800

/-- A single zero-trim certificate begins at 524. Only the first chord's
minimum is interior, so the other three use the right endpoint test. -/
theorem combined_reserve_through_800 {r0 r1 r2 r3 : ℕ → ℤ} {scale : ℤ}
    (scalePositive : 0 < scale)
    (c0 : ∀ j, j+2 ≤ 137 → r0 (j+2)-2*r0 (j+1)+r0 j ≤ 2706950365*scale)
    (c1 : ∀ j, 137 ≤ j → j+2 ≤ 275 → r1 (j+2)-2*r1 (j+1)+r1 j ≤ 2189547582*scale)
    (c2 : ∀ j, 275 ≤ j → j+2 ≤ 413 → r2 (j+2)-2*r2 (j+1)+r2 j ≤ 1799976137*scale)
    (c3 : ∀ j, 413 ≤ j → j+2 ≤ 551 → r3 (j+2)-2*r3 (j+1)+r3 j ≤ 1508511915*scale)
    (a0 : 82519701717753*scale ≤ r0 0) (b0 : 60157534190426*scale ≤ r0 137)
    (a1 : 60332697878861*scale ≤ r1 137) (b1 : 39275436568013*scale ≤ r1 275)
    (a2 : 39376510382324*scale ≤ r2 275) (b2 : 19613628117474*scale ≤ r2 413)
    (a3 : 19673802603857*scale ≤ r3 413) (b3 : 1047084739980*scale ≤ r3 551)
    {i : ℕ} (inside : i ≤ 551) :
    20450873*(33568+32*(i:ℤ))*scale ≤
      (if i ≤ 137 then r0 i else if i ≤ 275 then r1 i else if i ≤ 413 then r2 i else r3 i) := by
  have smaller : 33568+32*(i:ℤ) ≤ 51200 := by omega
  apply ((mul_le_mul_of_nonneg_left smaller (by norm_num : (0:ℤ) ≤ 20450873))
    |> fun bound => mul_le_mul_of_nonneg_right bound scalePositive.le).trans
  split_ifs with h0 h1 h2
  · refine reserve_lower_bound (D:=137) (error:=2706950365*scale)
      (mul_pos (by norm_num) scalePositive) (by decide) c0 a0 b0 ?_ h0
    have test : (0:ℤ) ≤ (4*370852200005*(22610398270664322-274*20450873*51200)-
        95531086455339^2)*scale^2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    norm_num
    nlinarith only [test]
  · exact funded_chord (left:=137) (D:=138) scalePositive (by decide) (by norm_num)
      c1 a1 b1 (by norm_num) (by norm_num) (by omega) h1
  · exact funded_chord (left:=275) (D:=138) scalePositive (by decide) (by norm_num)
      c2 a2 b2 (by norm_num) (by norm_num) (by omega) h2
  · exact funded_chord (left:=413) (D:=138) scalePositive (by decide) (by norm_num)
      c3 a3 b3 (by norm_num) (by norm_num) (by omega) inside

#print axioms combined_reserve_through_800

end OppermannP2.FiniteFeeChord
