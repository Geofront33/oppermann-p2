import OppermannP2.D9Margin
import OppermannP2.Analytic.D9TerminalSpatialCertificate
import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableAddressMonotone
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Lower bounds for D9 margins throughout a range of heights. -/

namespace OppermannP2.D9Terminal

open Finset
open HalfTable (scale roundProduct AddressMonotone)
open HalfTable.Packed (Rows lane expandQuarter)
open FineD9 (initialWord)
open SievePointwise (dyadicSquareDebit)
open BrunBudget (unit ceilDiv scaleWord productWord)
open LegendreP2.FiniteSieve.SimdWords (drop digit_drop)
open private heightResidue productWord_ceil from OppermannP2.Analytic.D9TerminalSpatialCertificate

/-- An affine payout less a geometric charge is bounded below on an
interval by the smaller endpoint value. -/
theorem height_envelope_ge_min {left right x intercept slope spatial ratio : ℝ}
    (left_le : left ≤ x) (le_right : x ≤ right) (decay : 0 < ratio) (charge : 0 ≤ spatial) :
    min (intercept-slope*left-spatial*ratio^left) (intercept-slope*right-spatial*ratio^right) ≤
      intercept-slope*x-spatial*ratio^x := by
  rcases (left_le.trans le_right).lt_or_eq with separated | rfl
  · let a := (right-x)/(right-left)
    let b := (x-left)/(right-left)
    have gap : 0 < right-left := sub_pos.mpr separated
    have a_nonnegative : 0 ≤ a := div_nonneg (sub_nonneg.mpr le_right) gap.le
    have b_nonnegative : 0 ≤ b := div_nonneg (sub_nonneg.mpr left_le) gap.le
    have weights : a+b=1 := by
      dsimp [a,b]
      field_simp [gap.ne']
      ring
    have position : a*left+b*right=x := by
      dsimp [a,b]
      field_simp [gap.ne']
      ring
    have convex := (convexOn_rpow_left decay).2 (Set.mem_univ left) (Set.mem_univ right)
      a_nonnegative b_nonnegative weights
    change ratio^(a*left+b*right) ≤ a*ratio^left+b*ratio^right at convex
    rw [position] at convex
    let l := intercept-slope*left-spatial*ratio^left
    let r := intercept-slope*right-spatial*ratio^right
    change min l r ≤ _
    have baseline : min l r ≤ a*l+b*r := by
      calc
        min l r = a*min l r+b*min l r := by rw [←add_mul,weights,one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left l r) a_nonnegative)
          (mul_le_mul_of_nonneg_left (min_le_right l r) b_nonnegative)
    refine baseline.trans ?_
    calc
      a*l+b*r = (a+b)*intercept-slope*(a*left+b*right)-spatial*(a*ratio^left+b*ratio^right) := by
        dsimp [l,r]
        ring
      _ ≤ intercept-slope*x-spatial*ratio^x := by
        rw [weights,one_mul,position]
        exact sub_le_sub_left (mul_le_mul_of_nonneg_left convex charge) _
  · obtain rfl := le_antisymm le_right left_le
    rw [min_self]

private theorem nat_div_lower {a b : ℕ} (positive : 0 < b) :
    (a:ℝ)/b-1 ≤ ((a/b:ℕ):ℝ) := by
  have integer : a < (a/b+1)*b := (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_self _)
  have real : (a:ℝ)<(((a/b:ℕ):ℝ)+1)*b := by exact_mod_cast integer
  have divided := (div_lt_iff₀ (Nat.cast_pos.mpr positive)).mpr real
  linarith only [divided]

/-- Both downward roundings in the D9 initial word cost at most two units
when the rough mass is at most the normalization scale. -/
theorem initial_payout_lower {B J Y : ℕ} (positive : 0 < Y) (room : J ≤ 3*Y)
    (normalized : B ≤ scale) :
    (B:ℝ)*(3*Y-(J:ℝ))/Y-2 ≤ ((B*initialWord J Y/scale:ℕ):ℝ) := by
  have scale_pos : 0 < scale := by decide
  have den : (0:ℝ)<scale := Nat.cast_pos.mpr scale_pos
  have first := nat_div_lower (a:=scale*(3*Y-J)) positive
  have second := nat_div_lower (a:=B*initialWord J Y) scale_pos
  change (((scale*(3*Y-J):ℕ):ℝ)/Y)-1 ≤ (initialWord J Y:ℝ) at first
  rw [Nat.cast_mul,Nat.cast_sub room] at first
  push_cast at first second
  have factor : (0:ℝ) ≤ (B:ℝ)/scale := by positivity
  have loss : (B:ℝ)/scale ≤ 1 := (div_le_one den).mpr (by exact_mod_cast normalized)
  have bound := mul_le_mul_of_nonneg_left first factor
  have expand : (B:ℝ)/scale*((scale:ℝ)*(3*Y-(J:ℝ))/Y-1) =
      (B:ℝ)*(3*Y-(J:ℝ))/Y-(B:ℝ)/scale := by
    field_simp [den.ne', (Nat.cast_pos.mpr positive : (0:ℝ)<Y).ne']
  rw [expand,div_mul_eq_mul_div] at bound
  linarith only [bound,loss,second]

noncomputable def envelopeRatio : ℝ := 193/250

private theorem ceil_upper {x y : ℕ} (positive : 0 < y) :
    (ceilDiv x y:ℝ) ≤ (x:ℝ)/y+1 := by
  have integer : ceilDiv x y*y ≤ x+y := by
    unfold ceilDiv
    exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le ..)
  have real : (ceilDiv x y:ℝ)*y ≤ (x:ℝ)+y := by exact_mod_cast integer
  apply (le_div_iff₀ (Nat.cast_pos.mpr positive)).mpr at real
  simpa only [add_div,div_self (Nat.cast_pos.mpr positive : (0:ℝ)<y).ne'] using real

private theorem residue_enclosure : ∀ r : Fin 8, heightResidue r.val*250^r.val ≤ unit*193^r.val := by
  decide +kernel

theorem heightWord_le_geometric (d : ℕ) :
    (heightWord d:ℝ) ≤ (unit:ℝ)*envelopeRatio^d+1 := by
  let r := d%8
  let q := envelopeRatio
  let denom : ℕ := 2^(3*(d/8))
  have denom_pos : 0 < denom := by dsimp [denom]; positivity
  have q_nonnegative : 0 ≤ q := by norm_num [q,envelopeRatio]
  have r_range : r<8 := Nat.mod_lt _ (by decide)
  have res := residue_enclosure ⟨r,r_range⟩
  have res_real : (heightResidue r:ℝ)*250^r ≤ (unit:ℝ)*193^r := by exact_mod_cast res
  have res_le : (heightResidue r:ℝ) ≤ (unit:ℝ)*q^r := by
    have divided := (le_div_iff₀ (by positivity : (0:ℝ)<250^r)).mpr res_real
    simpa only [q,envelopeRatio,div_pow,mul_div_assoc] using divided
  have chunk : (1:ℝ)/denom ≤ q^(8*(d/8)) := by
    calc
      _ = ((1:ℝ)/8)^(d/8) := by
        dsimp [denom]
        push_cast
        rw [pow_mul (2:ℝ) 3,one_div_pow]
        norm_num
      _ ≤ (q^8)^(d/8) := pow_le_pow_left₀ (by norm_num) (by norm_num [q,envelopeRatio]) _
      _ = _ := (pow_mul q 8 (d/8)).symm
  calc
    (heightWord d:ℝ) ≤ (heightResidue r:ℝ)/denom+1 := by
      simpa only [heightWord,scaleWord,r,denom,Nat.mul_one] using
        ceil_upper (x:=heightResidue r) denom_pos
    _ ≤ (unit:ℝ)*q^r/denom+1 := add_le_add
      (div_le_div_of_nonneg_right res_le (Nat.cast_nonneg denom)) le_rfl
    _ = (unit:ℝ)*q^r*(1/denom)+1 := by ring
    _ ≤ (unit:ℝ)*q^r*q^(8*(d/8))+1 := add_le_add
      (mul_le_mul_of_nonneg_left chunk (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg q_nonnegative _))) le_rfl
    _ = (unit:ℝ)*q^d+1 := by rw [mul_assoc,←pow_add,Nat.mod_add_div]

theorem spatial_payout_upper {cost : ℕ} (normal : cost ≤ unit) (d : ℕ) :
    (productWord (heightWord d) cost:ℝ) ≤ (cost:ℝ)*envelopeRatio^d+2 := by
  have u : (0:ℝ)<unit := by norm_num [unit]
  have charge := mul_le_mul_of_nonneg_right (heightWord_le_geometric d) (Nat.cast_nonneg cost)
  have rounding : (cost:ℝ)/unit≤1 := (div_le_one u).mpr (by exact_mod_cast normal)
  calc
    _ ≤ (heightWord d:ℝ)*cost/unit+1 := productWord_ceil _ _
    _ ≤ ((unit:ℝ)*envelopeRatio^d+1)*cost/unit+1 := add_le_add
      (div_le_div_of_nonneg_right charge u.le) le_rfl
    _ = (cost:ℝ)*envelopeRatio^d+(cost:ℝ)/unit+1 := by
      field_simp [u.ne']
    _ ≤ _ := by linarith only [rounding]

theorem offset_antitone : Antitone offset := by
  intro a b lo
  unfold offset
  omega

theorem topRead_le_at_left {capacity : ℕ} {words : Rows} {tail start first h Y split : ℕ}
    (ordered : AddressMonotone capacity (expandQuarter words))
    (known : drop (lane words true) start=tail) (later : first ≤ h)
    (fits : offset first+4*Y < capacity) (available : start≤(offset h+4*(4*split+1)+3)/4) :
    topRead tail start h Y split ≤ topRead tail start first Y split := by
  unfold topRead
  apply sum_le_sum
  intro q hq
  have q_bounds := mem_Ico.mp hq
  have offset_order := offset_antitone later
  have now : start≤(offset h+4*(q+1)+3)/4 := by omega
  have old : start≤(offset first+4*(q+1)+3)/4 := by omega
  have later_address : offset h+4*(q+1)≤offset first+4*(q+1) := Nat.add_le_add_right offset_order _
  have last_address : offset first+4*(q+1)<capacity := by omega
  have word := ordered true _ _ later_address last_address
  simp only [topQuarter,←known,digit_drop,Nat.add_sub_of_le now,Nat.add_sub_of_le old]
  unfold roundProduct LegendreP2.Elementary.up
  apply Nat.div_le_div_right
  apply Nat.sub_le_sub_right
  apply Nat.add_le_add_right
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left word _)

theorem square_debit_le_at_left {first a z Q budget : ℕ} (ordered : first ≤ a)
    (near_pos : 0 < 2^(z/4)-1) (known : dyadicSquareDebit first z Q ≤ budget) :
    dyadicSquareDebit a z Q ≤ budget := by
  let near := 2^(z/4)-1
  let low := 2^(first/24)
  let high := 2^(a/24)
  let charge := 31*z*Q
  have low_pos : 0 < low := Nat.two_pow_pos _
  have compare : low ≤ high := Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right ordered)
  change (charge*(low+2*near)) ⌈/⌉ (50*near*low) ≤ budget at known
  have first_word : charge*(low+2*near) ≤ budget*(50*near*low) := by
    rw [Nat.mul_comm budget]
    exact (ceilDiv_le_iff_le_mul (Nat.mul_pos (Nat.mul_pos (by decide) near_pos) low_pos)).mp known
  have rate : charge ≤ budget*(50*near) := by
    apply Nat.le_of_mul_le_mul_right _ low_pos
    calc
      charge*low ≤ budget*(50*near*low) :=
        (Nat.mul_le_mul_left charge (Nat.le_add_right low _)).trans first_word
      _ = budget*(50*near)*low := (Nat.mul_assoc budget (50*near) low).symm
  change (charge*(high+2*near)) ⌈/⌉ (50*near*high) ≤ budget
  apply (ceilDiv_le_iff_le_mul (Nat.mul_pos (Nat.mul_pos (by decide) near_pos)
    (low_pos.trans_le compare))).mpr
  rw [Nat.mul_comm (50*near*high) budget]
  have delta := Nat.mul_le_mul_right (high-low) rate
  have split : low+(high-low)=high := Nat.add_sub_of_le compare
  calc
    charge*(high+2*near) = charge*((low+(high-low))+2*near) := congrArg (fun f => charge*(f+2*near)) split.symm
    _ = charge*(low+2*near)+charge*(high-low) := by ring
    _ ≤ budget*(50*near*low)+budget*(50*near)*(high-low) := Nat.add_le_add first_word delta
    _ = budget*(50*near*(low+(high-low))) := by ring
    _ = budget*(50*near*high) := congrArg (fun f => budget*(50*near*f)) split

noncomputable def envelopeMargin (B Y first harmonic late squares refund spatial pieces : ℕ) (d : ℝ) : ℝ :=
  (B:ℝ)*(3*Y-4*((first:ℝ)+1))/Y-harmonic-late-squares+refund-pieces-4
    -(4*(B:ℝ)/Y)*d-(spatial:ℝ)*envelopeRatio^d

/-- A common lower bound at the endpoints applies to the outward-rounded
integer D9 ledger anywhere between them. -/
theorem integer_margin_of_endpoints {B Y first last h harmonic late squares refund spatial pieces reserve : ℕ}
    (inside : first ≤ h) (below : h ≤ last) (live : 0 < Y) (fit : 4*(h+1) ≤ 3*Y)
    (base_normal : B ≤ scale) (spatial_normal : spatial ≤ unit)
    (left : (reserve:ℝ) < envelopeMargin B Y first harmonic late squares refund spatial pieces 0)
    (right : (reserve:ℝ) < envelopeMargin B Y first harmonic late squares refund spatial pieces (last-first:ℕ)) :
    (reserve:ℤ) < ((B*initialWord (4*(h+1)) Y/scale:ℕ):ℤ) -
      ((harmonic+(productWord (heightWord (h-first)) spatial+pieces)+late:ℕ):ℤ) - squares+refund := by
  let d := h-first
  have bound : envelopeMargin B Y first harmonic late squares refund spatial pieces d ≥
      min (envelopeMargin B Y first harmonic late squares refund spatial pieces 0)
          (envelopeMargin B Y first harmonic late squares refund spatial pieces (last-first:ℕ)) := by
    unfold envelopeMargin
    exact height_envelope_ge_min (Nat.cast_nonneg d)
      (by exact_mod_cast Nat.sub_le_sub_right below first)
      (by norm_num [envelopeRatio]) (Nat.cast_nonneg spatial)
  have positive := (lt_min left right).trans_le bound
  have gross := initial_payout_lower live fit base_normal
  have space := spatial_payout_upper spatial_normal d
  have height_eq : (h:ℝ)=(first:ℝ)+d := by
    dsimp [d]
    rw [Nat.cast_sub inside]
    ring
  have payout_eq : (B:ℝ)*(3*Y-((4*(h+1):ℕ):ℝ))/Y =
      (B:ℝ)*(3*Y-4*((first:ℝ)+1))/Y-(4*(B:ℝ)/Y)*d := by
    push_cast
    rw [height_eq]
    ring
  rw [payout_eq] at gross
  unfold envelopeMargin at positive
  rw [Real.rpow_natCast] at positive
  have real : (reserve:ℝ) < ((B*initialWord (4*(h+1)) Y/scale:ℕ):ℝ) -
      ((harmonic+(productWord (heightWord d) spatial+pieces)+late:ℕ):ℝ) - squares+refund := by
    push_cast
    linarith only [positive,gross,space]
  apply (Int.cast_lt (R:=ℝ)).mp
  simpa only [Int.cast_sub,Int.cast_add,Int.cast_natCast] using real

/-- With uniform debit bounds a single right-end payout suffices. -/
theorem integer_margin_of_right {ceiling h B rough Y harmonic spatial late top squares squareDebit refund : ℕ}
    (below : h < ceiling) (base : B ≤ rough) (physical : top ≤ late)
    (square : squareDebit ≤ squares)
    (right : (0:ℤ) < ((B*initialWord (4*ceiling) Y/scale:ℕ):ℤ) -
      ((harmonic+spatial+late:ℕ):ℤ) - squares+refund) :
    (0:ℤ) < ((rough*initialWord (4*(h+1)) Y/scale:ℕ):ℤ) -
      ((harmonic+spatial+top:ℕ):ℤ) - squareDebit+refund := by
  have weight : initialWord (4*ceiling) Y ≤ initialWord (4*(h+1)) Y := by
    unfold initialWord
    exact Nat.div_le_div_right (Nat.mul_le_mul_left scale (Nat.sub_le_sub_left (by omega) _))
  have gross : ((B*initialWord (4*ceiling) Y/scale:ℕ):ℤ) ≤
      ((rough*initialWord (4*(h+1)) Y/scale:ℕ):ℤ) :=
    Int.ofNat_le.mpr (Nat.div_le_div_right (Nat.mul_le_mul base weight))
  have debit : ((harmonic+spatial+top:ℕ):ℤ) ≤ ((harmonic+spatial+late:ℕ):ℤ) :=
    Int.ofNat_le.mpr (Nat.add_le_add_left physical _)
  exact right.trans_le (add_le_add (sub_le_sub (sub_le_sub gross debit) (Int.ofNat_le.mpr square)) le_rfl)

#print axioms height_envelope_ge_min
#print axioms initial_payout_lower
#print axioms spatial_payout_upper
#print axioms topRead_le_at_left
#print axioms square_debit_le_at_left
#print axioms integer_margin_of_endpoints
#print axioms integer_margin_of_right

end OppermannP2.D9Terminal
