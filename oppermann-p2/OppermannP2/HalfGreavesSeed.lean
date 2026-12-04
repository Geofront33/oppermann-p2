import OppermannP2.HalfGreavesRecurrence
import OppermannP2.HalfWheel
import OppermannP2.Finite
import LegendreP2.GreavesWheelSeed
import LegendreP2.GreavesStride

/-! The actual period-six Greaves seed on a translated half tent. The
residue-class argument adapts LegendreP2.GreavesWheelMass (Apache-2.0). -/

namespace OppermannP2.HalfGreaves.Recurrence

open Finset LegendreP2.FiniteSieve
open LegendreP2.Greaves.Wheel (mass residues)
open LegendreP2
open private integerTent integerTent_zero from OppermannP2.HalfWheel
open private point in_class scale_tent from LegendreP2.GreavesWheelMass
open private ceilings from LegendreP2.GreavesWheelSeed

noncomputable section

def hardWeight (n a : ℕ) (P : Finset ℕ) (m : ℕ) : ℝ := by
  classical
  exact if LegendreP2.BlockSieve.Rough P m then peakWeight n a m else 0

private theorem class_sum {n a d W r : ℕ}
    (hr : 0 < (halfRadius n : ℝ)) (hd : 0 < d) (hW : r < W) :
    (∑ m ∈ SieveMass.halfInterval n a,
      if d ∣ m ∧ m/d%W=r then peakWeight n a m else 0) =
      2 * latticeTent (halfRadius n) ((W:ℝ)*d) ((r:ℝ)*d-(a+halfRadius n:ℕ)) / halfRadius n := by
  classical
  let f (m : ℤ) := if m ∈ Set.range (point d W r) then integerTent n a m else 0
  have hw : 0 < (W:ℤ) := by exact_mod_cast (by omega : 0 < W)
  have dz : 0 < (d:ℤ) := by exact_mod_cast hd
  have inj : Function.Injective (point d W r) := by
    intro i j h
    unfold point at h
    exact mul_right_cancel₀ hw.ne' (add_right_cancel (mul_right_cancel₀ dz.ne' h))
  have sx : Function.support f ⊆ Set.range (point d W r) := by
    intro m hm
    by_contra! h
    exact hm (ite_eq_right h)
  have sy : Function.support f ⊆ Set.range (fun m : ℕ => (m:ℤ)) := by
    intro m hm
    refine ⟨m.toNat, Int.toNat_of_nonneg ?_⟩
    by_contra! h
    have z := integerTent_zero (n := n) (left := a) (m := m) hr (by omega)
    exact hm (by simp [f, z])
  have eq (m : ℤ) : integerTent n a m =
      max 0 ((halfRadius n:ℝ)-|(m:ℝ)-(a+halfRadius n:ℕ)|) / halfRadius n := by
    unfold integerTent
    rw [← max_div_div_right hr.le, zero_div, sub_div, div_self hr.ne']
  have lattice :
      latticeTent (halfRadius n) ((W:ℝ)*d) ((r:ℝ)*d-(a+halfRadius n:ℕ)) / halfRadius n =
        ∑ m ∈ SieveMass.halfInterval n a, f m := calc
    _ = ∑' j : ℤ, f (point d W r j) := by
      rw [latticeTent, div_eq_mul_inv, ← tsum_mul_right]
      apply tsum_congr
      intro j
      have hh : point d W r j ∈ Set.range (point d W r) := ⟨j, rfl⟩
      rw [show f (point d W r j) = _ from ite_eq_left hh, eq, div_eq_mul_inv]
      simp only [point, Int.cast_mul, Int.cast_add, Int.cast_natCast]
      congr 4
      ring
    _ = ∑' j : ℤ, f j := inj.tsum_eq sx
    _ = ∑' m : ℕ, f m := ((Nat.cast_injective (R := ℤ)).tsum_eq sy).symm
    _ = _ := by
      apply tsum_eq_sum
      intro m hm
      have outside : ¬((a:ℤ) < m ∧ m < a+2*(halfRadius n:ℤ)) := by
        rintro ⟨lo, hi⟩
        exact hm (mem_Ioo.mpr ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩)
      simp [f, integerTent_zero hr outside]
  rw [mul_div_assoc, lattice, mul_sum]
  apply sum_congr rfl
  intro m _
  by_cases hh : d ∣ m ∧ m/d%W=r
  · simp only [ite_eq_left hh, f, ite_eq_left ((in_class hd hW).mpr hh)]
    rfl
  · rw [ite_eq_right hh]
    unfold f
    rw [ite_eq_right ((in_class hd hW).not.mpr hh), mul_zero]

/-- The normalized physical hard mass is exactly the translated, period-W
triangle divided by its squared radius. No bound on interval counts is assumed. -/
theorem actual_mass {n a d W : ℕ} (hr : 0 < (halfRadius n : ℝ))
    (hd : 0<d) (hw : 0<W) (P : Finset ℕ)
    (divides : ∀p∈P,p∣W) (pr : ∀p∈P,p.Prime) (cop : ∀p∈P,d.Coprime p) :
    softMass (SieveMass.halfInterval n a) (2 * halfRadius n : ℕ) d (hardWeight n a P) =
      mass W ((residues W P).image (fun r : ℕ=>(r:ℤ))) ((halfRadius n : ℝ)/d) (((a + halfRadius n : ℕ) : ℝ)/d)/((halfRadius n : ℝ)/d)^2 := by
  classical
  let R := residues W P
  have dt : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
  have split : multiples (SieveMass.halfInterval n a) d (hardWeight n a P) =
      ∑r∈R, ∑m∈SieveMass.halfInterval n a, if d∣m ∧ m/d%W=r then peakWeight n a m else 0 := by
    rw [sum_comm,multiples]
    apply sum_congr rfl
    intro m _
    by_cases hit : d∣m
    · obtain ⟨j,rfl⟩ := hit
      have rem : (d*j)/d=j := Nat.mul_div_cancel_left j hd
      have rr : j%W∈R ↔ BlockSieve.Rough P (d*j) := by
        simp only [R,residues,mem_filter,mem_range,Nat.mod_lt j hw,true_and,BlockSieve.Rough]
        constructor
        · intro h p hp div
          have ndiv : ¬p∣d := by
            intro dp
            have k := (Nat.coprime_iff_gcd_eq_one.mp (cop p hp))
            rw [Nat.gcd_eq_right dp] at k
            exact (pr p hp).ne_one k
          exact h p hp ((Nat.dvd_mod_iff (divides p hp)).mpr (((pr p hp).dvd_mul.mp div).resolve_left ndiv))
        · intro h p hp div
          exact h p hp (dvd_mul_of_dvd_right ((Nat.dvd_mod_iff (divides p hp)).mp div) _)
      simp only [dvd_mul_right,ite_true,rem,true_and,hardWeight]
      rw [←rr]
      by_cases mem : j%W∈R
      · simp [mem]
      · simp [mem]
    · simp [hit]
  rw [softMass,split,Greaves.Wheel.mass,Finset.sum_image (by exact Set.injOn_of_injective Nat.cast_injective)]
  have vals (r : ℕ) (hrR : r∈R) :
      (∑m∈SieveMass.halfInterval n a, if d∣m ∧ m/d%W=r then peakWeight n a m else 0)=
      2*d/(halfRadius n : ℝ)*latticeTent ((halfRadius n : ℝ)/d) W ((r:ℝ)-((a + halfRadius n : ℕ) : ℝ)/d) := by
    have rh : r<W := mem_range.mp (mem_filter.mp hrR).1
    rw [class_sum hr hd rh]
    have s := scale_tent (d:=(d:ℝ)) (by exact_mod_cast hd) ((halfRadius n : ℝ)/d) (W:ℝ) ((r:ℝ)-((a + halfRadius n : ℕ) : ℝ)/d)
    rw [div_mul_cancel₀ _ dt,sub_mul,div_mul_cancel₀ _ dt] at s
    rw [s];ring
  rw [sum_congr rfl vals,←mul_sum]
  simp only [Int.cast_natCast]
  push_cast
  field_simp [hr.ne', dt]
  rfl

/-- The period-six bound used to initialize the archived compressed tables. -/
theorem seed_sound {Q n a top : ℕ} (hn : 2 ≤ n) (hQ : 0 < Q) (xs : ℕ→ℕ)
    (hx : ∀ d s : ℕ, 0<d → s≤top → d^128≤2^s →
      (d:ℝ)/(2 * halfRadius n : ℕ) ≤ (xs s:ℝ)/Q) :
    WeightedSound Q (SieveMass.halfInterval n a) (2 * halfRadius n : ℕ) top
      ({2,3}:Finset ℕ) (hardWeight n a {2,3}) (LegendreP2.Greaves.Wheel.Six.seed Q xs) := by
  intro d s hd hs sc cop u
  have div (p : ℕ) (hp : p ∈ ({2,3}:Finset ℕ)) : p ∣ 6 := by
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl|rfl <;> decide
  have pr (p : ℕ) (hp : p ∈ ({2,3}:Finset ℕ)) : p.Prime := by
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl|rfl <;> decide
  have hr : 0 < (halfRadius n : ℝ) := by
    exact_mod_cast (by unfold halfRadius; omega : 0 < halfRadius n)
  have eq := actual_mass (a := a) hr hd (W:=6) (by decide) ({2,3}:Finset ℕ) div pr cop
  have r : (residues 6 ({2,3}:Finset ℕ)).image (fun r : ℕ=>(r:ℤ)) =
      LegendreP2.Greaves.Wheel.Six.classes := by decide +kernel
  rw [r] at eq
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have qp : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have den : 0 < ((2 * halfRadius n : ℕ) : ℝ) := by push_cast; positivity
  have ep := (div_le_div_iff₀ den qp).mp (hx d s hd hs sc)
  push_cast at ep
  have num : (Q:ℝ) ≤ 2*((halfRadius n:ℝ)/d)*(xs s) := by
    rw [show 2*((halfRadius n:ℝ)/d)*(xs s)=2*(halfRadius n:ℝ)*xs s/d by ring,
      le_div_iff₀ dp]
    linarith only [ep]
  have out := ceilings hQ (div_pos hr dp) (((a+halfRadius n:ℕ):ℝ)/d) num
  rw [eq]
  cases u with
  | false => simpa [sign, Table.atSign, LegendreP2.Greaves.Wheel.Six.seed] using out.2
  | true => simpa [sign, Table.atSign, LegendreP2.Greaves.Wheel.Six.seed] using out.1

theorem row_seed_sound {lo hi n a : ℕ} (hn : 511 ≤ n) (hlo : 1 ≤ lo)
    (row : InFiniteScore lo hi n) :
    let top := lo+511
    let H := 2 * halfRadius n
    WeightedSound Grid.Q (SieveMass.halfInterval n a) H top
      ({2,3}:Finset ℕ) (hardWeight n a {2,3})
      (LegendreP2.Greaves.Wheel.Six.seed Grid.Q (fun s => Grid.upper ((s:ℤ)-(lo-1:ℕ)))) := by
  intro top H
  apply seed_sound (by omega) (by decide)
  intro d s hd _ sc
  let h := lo-1
  have hp : 0 < Cutpoints.edge h := by unfold Cutpoints.edge; positivity
  have hH : Cutpoints.edge h ≤ (H:ℝ) := by
    have e : Cutpoints.edge h ^ 128 = (2:ℝ)^h := by
      rw [Cutpoints.edge, ← Real.rpow_mul_natCast (by norm_num),
        show (h:ℝ)/128*((128:ℕ):ℝ) = h by norm_num, Real.rpow_natCast]
    have len : 2^h ≤ H^128 := half_length_score hn hlo row.1
    apply (pow_le_pow_iff_left₀ hp.le (Nat.cast_nonneg H) (by decide : 128 ≠ 0)).mp
    rw [e]
    exact_mod_cast len
  have hg := Grid.upper_bound ((s:ℤ)-h)
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Cutpoints.edge, sub_div,
    Real.rpow_sub (by norm_num)] at hg
  apply (div_le_div_of_nonneg_left (Nat.cast_nonneg d) hp hH).trans
  apply (div_le_div_of_nonneg_right ((LegendreP2.FiniteSieve.scored_iff d s).mp sc) hp.le).trans
  apply (le_div_iff₀ (by norm_num [Grid.Q] : 0<(Grid.Q:ℝ))).mpr
  simpa [Cutpoints.edge, mul_comm, h] using hg

/-- Match the hard rough filter in the arithmetic table to the physical
half interval used for the Greaves charges. -/
theorem rough_multiples {n a d : ℕ} {z : ℝ} (w : ℕ→ℝ) :
    multiples (SieveMass.halfInterval n a) d
      (fun m => hardWeight n a (Nat.primesBelow ⌈z⌉₊) m * w m) =
      weightedMultiples n a d z w := by
  classical
  have eq (m : ℕ) :
      LegendreP2.BlockSieve.Rough (Nat.primesBelow ⌈z⌉₊) m ↔ SieveMass.Rough z m := by
    constructor
    · intro hr p pr dv
      by_contra! lo
      exact hr p (Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr lo, pr⟩) dv
    · intro hr p hp dv
      rcases Nat.mem_primesBelow.mp hp with ⟨lt, pr⟩
      exact (Nat.lt_ceil.mp lt).not_ge (hr p pr dv)
  unfold multiples weightedMultiples
  rw [SieveMass.halfSupport_eq, sum_filter]
  apply sum_congr rfl
  intro m _
  unfold hardWeight
  simp only [eq]
  by_cases h : SieveMass.Rough z m <;> by_cases hd : d ∣ m <;> simp [h, hd]

/-- A sound positive table word bounds the normalized physical packet
mass. The word can be read by the rounded-cell lemma directly. -/
theorem packet_readout {Q n a p top s : ℕ} {z : ℝ} {P B : Finset ℕ}
    {r : ℕ→ℝ} {t : Table}
    (tab : WeightedSound Q (SieveMass.halfInterval n a) (2 * halfRadius n : ℕ) top P
      (fun m => hardWeight n a (Nat.primesBelow ⌈z⌉₊) m * LegendreP2.Greaves.packetFactor B r m) t)
    (pp : p.Prime) (hs : s ≤ top) (sc : p^128 ≤ 2^s) (cop : ∀ q ∈ P, p.Coprime q) :
    normalizedPacket Q n a p z B r ≤ ((t.pos s).toNat : ℝ) := by
  have word := tab p s pp.pos hs sc cop true
  rw [softMass, rough_multiples] at word
  have ht : (t.pos s:ℝ) ≤ ((t.pos s).toNat:ℝ) := by exact_mod_cast Int.self_le_toNat (t.pos s)
  apply le_trans _ ht
  simp only [sign, Table.atSign, ite_true, mul_one] at word
  convert word using 1
  unfold normalizedPacket
  ring

/-- The negative zero-score word gives the actual rough half-tent lower
bound used by the final directed margin. -/
theorem base_readout {Q n a top : ℕ} {z : ℝ} {P : Finset ℕ} {t : Table}
    (tab : WeightedSound Q (SieveMass.halfInterval n a) (2 * halfRadius n : ℕ) top P
      (fun m => hardWeight n a (Nat.primesBelow ⌈z⌉₊) m * 1) t) :
    -(t.neg 0:ℝ) ≤ (Q:ℝ) / (2 * halfRadius n : ℕ) *
      ∑ m ∈ OppermannP2.SievePointwise.halfSupport n a z, peakWeight n a m := by
  have word := tab 1 0 (by decide) (Nat.zero_le top) (by decide) (by simp) false
  rw [softMass, rough_multiples] at word
  unfold weightedMultiples at word
  have h : (-(Q:ℝ)) * ((1:ℝ) / (2 * halfRadius n : ℕ) *
      ∑ m ∈ OppermannP2.SievePointwise.halfSupport n a z, peakWeight n a m) ≤ (t.neg 0:ℝ) := by
    simpa [sign, Table.atSign] using word
  have neg : -((Q:ℝ) / (2 * halfRadius n : ℕ) *
      ∑ m ∈ SievePointwise.halfSupport n a z, peakWeight n a m) ≤ (t.neg 0:ℝ) := by
    convert h using 1
    ring
  linarith only [neg]


end

end OppermannP2.HalfGreaves.Recurrence
