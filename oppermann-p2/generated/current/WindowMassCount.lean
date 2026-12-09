import ShiftedMainAt968
import ShiftedWindowAt968
import Batteries.Tactic.OpenPrivate

/-! The final count deduction only needs the normalized mass, square,
volume and rounding estimates for the same triangular window. -/

namespace OppermannP2.WindowMassCount

open Finset LegendreP2 Real
open TentTailCount (reference logReference cutoff signedMass)
open ScoreSieveShiftedMass (triangularMean shiftWidth residue mass_of_averaged_bounds)
open ScoreSieveAverage (average)
open scoped Classical
open private signedMass_le_counts from OppermannP2.Analytic.TentTailCount

noncomputable section

theorem rough_count_from_normalized_bounds_with_main {n A B : ℕ} {main fee divisor : ℝ}
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A < B) (hb : B ≤ n^2+2*n)
    (lp : 0 < logReference n)
    (rounded : (0.49:ℝ)*((B-A:ℕ):ℝ) ≤ (halfRadius (B-A):ℝ))
    (volume : (0.56:ℝ)/((31/250:ℝ)*logReference n) ≤ Volume.sieveVolume (cutoff n))
    (mass : (main-fee)*(halfRadius (B-A):ℝ)*Volume.sieveVolume (cutoff n)
      ≤ signedMass n A B)
    (square : ((((SievePointwise.halfSupport (B-A) A (cutoff n)).filter
      fun m => ¬Squarefree m).card):ℝ) ≤ (0.000001:ℝ)*(halfRadius (B-A):ℝ)*Volume.sieveVolume (cutoff n))
    (reserve : (112/125:ℝ)/divisor <
      (main-fee-(112/125:ℝ)*0.000001)*(0.49*0.56/(31/250)))
    (net : 0 ≤ main-fee-(112/125:ℝ)*0.000001) :
    ((B-A:ℕ):ℝ)/(divisor*logReference n) <
      (((Ioo A B).filter (fun m => IsP2 m ∧ ∀ p : ℕ, p.Prime → p ∣ m → cutoff n ≤ p)).card:ℝ) := by
  let H : ℝ := (B-A:ℕ)
  let L := logReference n
  let r : ℝ := halfRadius (B-A)
  let V := Volume.sieveVolume (cutoff n)
  let W := (Ioo A B).filter (fun m => ∀ p : ℕ, p.Prime → p ∣ m → cutoff n ≤ p)
  have cover : SievePointwise.halfSupport (B-A) A (cutoff n) ⊆ W := by
    intro m hm
    obtain ⟨⟨lo,hi⟩,rough⟩ := SievePointwise.mem_halfSupport.mp hm
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨lo,hi.trans_le (by unfold halfRadius; omega)⟩,rough⟩
  have upper := signedMass_le_counts hn ha hab.le hb cover
  have charged := mul_le_mul_of_nonneg_left square (by norm_num : (0:ℝ) ≤ 112/125)
  have bound :
      (main-fee-(112/125:ℝ)*0.000001)*(r*V) ≤
        (112/125:ℝ)*((W.filter IsP2).card:ℝ) := by
    change (main-fee)*r*V ≤ _ at mass
    change _ ≤ (112/125:ℝ)*(0.000001*r*V) at charged
    linarith only [mass,upper,charged]
  have H0 : 0 < H := by unfold H; exact_mod_cast Nat.sub_pos_of_lt hab
  have scale : (0.49*0.56/(31/250):ℝ)*(H/L) ≤ r*V := by
    calc
      _ = ((0.49:ℝ)*H)*((0.56:ℝ)/((31/250:ℝ)*L)) := by ring
      _ ≤ _ := mul_le_mul rounded volume (by positivity) (by positivity)
  have amount :
      (112/125:ℝ)*(H/(divisor*L)) <
        (main-fee-(112/125:ℝ)*0.000001)*(r*V) := by
    calc
      _ = ((112/125:ℝ)/divisor)*(H/L) := by ring
      _ < ((main-fee-(112/125:ℝ)*0.000001)*(0.49*0.56/(31/250)))*(H/L) :=
        mul_lt_mul_of_pos_right reserve (div_pos H0 lp)
      _ = (main-fee-(112/125:ℝ)*0.000001)*((0.49*0.56/(31/250):ℝ)*(H/L)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left scale net
  have count : H/(divisor*L) < ((W.filter IsP2).card:ℝ) :=
    lt_of_mul_lt_mul_left (amount.trans_le bound) (by norm_num)
  have same : W.filter IsP2 =
      (Ioo A B).filter (fun m => IsP2 m ∧ ∀ p : ℕ, p.Prime → p ∣ m → cutoff n ≤ p) := by
    ext m
    simp only [W,mem_filter]
    tauto
  rwa [same] at count

abbrev rough_count_from_normalized_bounds {n A B : ℕ} {fee divisor : ℝ} :=
  @rough_count_from_normalized_bounds_with_main n A B 0.00681 fee divisor

/-- Given a main term and an averaged spatial bound, no further sieve
partition is needed to count rough squarefree P₂ in the window. -/
theorem rough_count_from_spatial_with_main {n A B : ℕ} {main fee divisor : ℝ}
    (theta : DyadicPrimeMass.Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A < B)
    (hb : B ≤ n^2+2*n) (height : 600 ≤ logReference n)
    (length : 0.99 * sqrt (reference n) ≤ ((B-A:ℕ):ℝ))
    (harmonic : main ≤ triangularMean (shiftWidth (logReference n)) (ScoreSieveShiftedMass.harmonic n))
    (spatial : -((halfRadius (B-A):ℝ)*Volume.sieveVolume (cutoff n)*fee) ≤
      triangularMean (shiftWidth (logReference n)) (fun s =>
        average EulerScoreLaw.law (ScoreSieveFirstLayer.primesBelow (cutoff n)) (residue n A B s)))
    (reserve : (112/125:ℝ)/divisor <
      (main-fee-(112/125:ℝ)*0.000001)*(0.49*0.56/(31/250)))
    (net : 0 ≤ main-fee-(112/125:ℝ)*0.000001) :
    ((B-A:ℕ):ℝ)/(divisor*logReference n) <
      (((Ioo A B).filter (fun m => IsP2 m ∧ ∀ p : ℕ, p.Prime → p ∣ m → cutoff n ≤ p)).card:ℝ) := by
  obtain ⟨rounded,_,radius⟩ := ShiftedWindowAt968.rounded_radius_600 height length
  have lp : 0 < logReference n := by linarith only [height]
  have large : 3 ≤ cutoff n := by
    have raw : (3:ℝ) ≤ (31/250:ℝ)*logReference n+1 := by linarith only [height]
    exact raw.trans (add_one_le_exp _)
  have volume : (0.56:ℝ)/((31/250:ℝ)*logReference n) ≤ Volume.sieveVolume (cutoff n) := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<(31/250:ℝ)*logReference n)).mpr
    convert (ShiftedAddresses.volume_lower theta (by linarith only [height])).le using 1
    norm_num
  have mass := mass_of_averaged_bounds lp large harmonic spatial
  have square := (ShiftedWindowAt968.square_count_small_at_600 ha hab.le hb theta height radius).le
  exact rough_count_from_normalized_bounds_with_main hn ha hab hb lp rounded volume
    (by convert mass using 1; ring) (by simpa only [mul_assoc] using square) reserve net

theorem rough_count_from_spatial {n A B : ℕ} {fee divisor : ℝ}
    (theta : DyadicPrimeMass.Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A < B)
    (hb : B ≤ n^2+2*n) (height : 846 ≤ logReference n)
    (length : 0.99 * sqrt (reference n) ≤ ((B-A:ℕ):ℝ))
    (spatial : -((halfRadius (B-A):ℝ)*Volume.sieveVolume (cutoff n)*fee) ≤
      triangularMean (shiftWidth (logReference n)) (fun s =>
        average EulerScoreLaw.law (ScoreSieveFirstLayer.primesBelow (cutoff n)) (residue n A B s)))
    (reserve : (112/125:ℝ)/divisor <
      (0.00681-fee-(112/125:ℝ)*0.000001)*(0.49*0.56/(31/250)))
    (net : 0 ≤ 0.00681-fee-(112/125:ℝ)*0.000001) :
    ((B-A:ℕ):ℝ)/(divisor*logReference n) <
      (((Ioo A B).filter (fun m => IsP2 m ∧ ∀ p : ℕ, p.Prime → p ∣ m → cutoff n ≤ p)).card:ℝ) :=
  rough_count_from_spatial_with_main theta hn ha hab hb (by linarith only [height]) length
    (ShiftedMainAt968.shifted_main_at_846 theta height).le spatial reserve net

theorem count_at_1300_from_spatial {n A B : ℕ} (theta : DyadicPrimeMass.Theta4)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A < B) (hb : B ≤ n^2+2*n)
    (height : 1300 ≤ TailHeight.height2 n)
    (length : 0.99 * sqrt (reference n) ≤ ((B-A:ℕ):ℝ))
    (spatial : -((halfRadius (B-A):ℝ)*Volume.sieveVolume (cutoff n)*0.0064) ≤
      triangularMean (shiftWidth (logReference n)) (fun s =>
        average EulerScoreLaw.law (ScoreSieveFirstLayer.primesBelow (cutoff n)) (residue n A B s))) :
    ((B-A:ℕ):ℝ)/(1000*logReference n) <
      (((Ioo A B).filter (fun m => IsP2 m ∧ ∀ p : ℕ, p.Prime → p ∣ m → cutoff n ≤ p)).card:ℝ) :=
  rough_count_from_spatial theta hn ha hab hb
    (ShiftedWindowAt968.log_floor_846 (by linarith only [height])) length
    spatial (by norm_num) (by norm_num)

theorem count_at_1250_from_spatial {n A B : ℕ} (theta : DyadicPrimeMass.Theta4)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A < B) (hb : B ≤ n^2+2*n)
    (height : 1250 ≤ TailHeight.height2 n)
    (length : 0.99 * sqrt (reference n) ≤ ((B-A:ℕ):ℝ))
    (spatial : -((halfRadius (B-A):ℝ)*Volume.sieveVolume (cutoff n)*0.006706) ≤
      triangularMean (shiftWidth (logReference n)) (fun s =>
        average EulerScoreLaw.law (ScoreSieveFirstLayer.primesBelow (cutoff n)) (residue n A B s))) :
    ((B-A:ℕ):ℝ)/(4000*logReference n) <
      (((Ioo A B).filter (fun m => IsP2 m ∧ ∀ p : ℕ, p.Prime → p ∣ m → cutoff n ≤ p)).card:ℝ) :=
  rough_count_from_spatial theta hn ha hab hb (ShiftedWindowAt968.log_floor_846 (by linarith only [height])) length
    spatial (by norm_num) (by norm_num)

theorem count_at_1240_from_spatial {n A B : ℕ} (theta : DyadicPrimeMass.Theta4)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A < B) (hb : B ≤ n^2+2*n)
    (height : 1240 ≤ TailHeight.height2 n)
    (length : 0.99 * sqrt (reference n) ≤ ((B-A:ℕ):ℝ))
    (spatial : -((halfRadius (B-A):ℝ)*Volume.sieveVolume (cutoff n)*0.006491) ≤
      triangularMean (shiftWidth (logReference n)) (fun s =>
        average EulerScoreLaw.law (ScoreSieveFirstLayer.primesBelow (cutoff n)) (residue n A B s))) :
    ((B-A:ℕ):ℝ)/(1300*logReference n) <
      (((Ioo A B).filter (fun m => IsP2 m ∧ ∀ p : ℕ, p.Prime → p ∣ m → cutoff n ≤ p)).card:ℝ) :=
  rough_count_from_spatial theta hn ha hab hb (ShiftedWindowAt968.log_floor_846 (by linarith only [height])) length
    spatial (by norm_num) (by norm_num)

theorem count_at_1230_from_spatial {n A B : ℕ} (theta : DyadicPrimeMass.Theta4)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A < B) (hb : B ≤ n^2+2*n)
    (height : 1230 ≤ TailHeight.height2 n)
    (length : 0.99 * sqrt (reference n) ≤ ((B-A:ℕ):ℝ))
    (spatial : -((halfRadius (B-A):ℝ)*Volume.sieveVolume (cutoff n)*0.006641) ≤
      triangularMean (shiftWidth (logReference n)) (fun s =>
        average EulerScoreLaw.law (ScoreSieveFirstLayer.primesBelow (cutoff n)) (residue n A B s))) :
    ((B-A:ℕ):ℝ)/(2500*logReference n) <
      (((Ioo A B).filter (fun m => IsP2 m ∧ ∀ p : ℕ, p.Prime → p ∣ m → cutoff n ≤ p)).card:ℝ) :=
  rough_count_from_spatial theta hn ha hab hb (ShiftedWindowAt968.log_floor_846 height) length
    spatial (by norm_num) (by norm_num)

#print axioms rough_count_from_normalized_bounds
#print axioms count_at_1300_from_spatial
#print axioms count_at_1250_from_spatial
#print axioms count_at_1240_from_spatial
#print axioms count_at_1230_from_spatial

end
end OppermannP2.WindowMassCount
