import OppermannP2.HalfTerminalQuadraticCompressedBudget

/-! Bound the cost of interpolated head quotes by the cost of three quote tapes. -/

namespace OppermannP2.HalfTerminalQuadratic.CompressedTail

open Finset LegendreP2
open LegendreP2.Elementary (up)
open LegendreP2.FiniteTriangle (up_real)
open Joint.PrimeSegments (scoreAt recorded)
open Greaves.Bank (numbers span)
open LegendreP2.FiniteSieve (ReciprocalBin)
open private up_le_div_add_one up_product_le increment_le_inv from OppermannP2.HalfTerminalQuadraticSharedTail
open private cut₁ cut₂ from OppermannP2.HalfTerminalQuadraticBankFees

set_option Elab.async false
set_option maxRecDepth 30000

private def mix (t : ℝ) (left right correction : ℕ) : ℝ :=
  (1-t)*left+t*right+correction

private def near (t : ℝ) (left right correction actual : ℕ) : Prop :=
  mix t left right correction ≤ actual ∧ (actual:ℝ) ≤ mix t left right correction+1

private theorem scalar_le_with_slack {t : ℝ} (lo : 0≤t) (hi : t≤1)
    {a b c value p q slack : ℕ} (positive : 0<q) (size : p≤q)
    (compare : (value:ℝ) ≤ mix t a b c+slack) :
    (up (value*p) q:ℝ) ≤ mix t (up (a*p) q) (up (b*p) q) (up (c*p) q)+(slack+1:ℕ) := by
  let r : ℝ := (p:ℝ)/q
  have coeff : 0≤r := by dsimp [r]; positivity
  have top : r≤1 := by
    dsimp [r]
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast size)
  have first (x : ℕ) : (x:ℝ)*r ≤ up (x*p) q := by
    simpa only [r,Nat.cast_mul,mul_div_assoc] using up_real (x*p) q positive
  have aMix := mul_le_mul_of_nonneg_left (first a) (sub_nonneg.mpr hi)
  have bMix := mul_le_mul_of_nonneg_left (first b) lo
  have mixBound : mix t a b c*r ≤ mix t (up (a*p) q) (up (b*p) q) (up (c*p) q) := by
    unfold mix
    linarith only [aMix,bMix,first c]
  have rounding := up_product_le value p q positive
  change (up (value*p) q:ℝ) ≤ (value:ℝ)*r+1 at rounding
  have shifted := mul_le_mul_of_nonneg_right compare coeff
  push_cast
  nlinarith only [mixBound,rounding,shifted,mul_le_mul_of_nonneg_left top (show (0:ℝ) ≤ (slack:ℝ) by positivity)]

private theorem scalar_le {t : ℝ} (lo : 0≤t) (hi : t≤1)
    {a b c value p q : ℕ} (positive : 0<q) (size : p≤q)
    (compare : (value:ℝ) ≤ mix t a b c+1) :
    (up (value*p) q:ℝ) ≤ mix t (up (a*p) q) (up (b*p) q) (up (c*p) q)+2 := by
  simpa only [Nat.cast_one,Nat.reduceAdd,Nat.cast_ofNat] using
    scalar_le_with_slack (slack:=1) lo hi positive size (by simpa only [Nat.cast_one] using compare)

private theorem difference_le {t : ℝ} (lo : 0≤t) (hi : t≤1)
    {a b c x A B C X : ℕ} (first : near t a b c x) (next : near t A B C X) :
    ((x-X:ℕ):ℝ) ≤ mix t (a-A) (b-B) (c-C)+1 := by
  have mono (m n : ℕ) : (m:ℝ)-n ≤ ((m-n:ℕ):ℝ) := by
    rcases le_total n m with order | order
    · rw [Nat.cast_sub order]
    · simp [Nat.sub_eq_zero_of_le order,sub_nonpos.mpr (by exact_mod_cast order : (m:ℝ)≤n)]
  rcases le_total X x with order | order
  · rw [Nat.cast_sub order]
    have dA := mul_le_mul_of_nonneg_left (mono a A) (sub_nonneg.mpr hi)
    have dB := mul_le_mul_of_nonneg_left (mono b B) lo
    have start := first.2
    have stop := next.1
    unfold mix at start stop ⊢
    linarith only [start,stop,dA,dB,mono c C]
  · rw [Nat.sub_eq_zero_of_le order,Nat.cast_zero]
    have one : 0≤1-t := sub_nonneg.mpr hi
    unfold mix
    positivity

private theorem centeredFee_mix {k : ℕ} (large : 3200≤k)
    {t : ℝ} (lo : 0≤t) (hi : t≤1) {a b c x A B C X : ℕ}
    (first : near t a b c x) (next : near t A B C X) :
    (centeredFee k x X:ℝ) ≤
      mix t (centeredFee k a A) (centeredFee k b B) (centeredFee k c C)+6 := by
  have kpos : 0<k := by omega
  have positive : 0 < incDenominator k := by unfold incDenominator; positivity
  have size : incNumerator k ≤ incDenominator k := by
    apply (Nat.cast_le (α:=ℝ)).mp
    have kp : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have dp : (0:ℝ) < incDenominator k := by exact_mod_cast positive
    have bound := (increment_le_inv kpos).trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) kp)
    exact (div_le_one dp).mp (by simpa using bound)
  have ticks : centeredUpperTicks (k+1)≤centeredPrecision := by
    unfold centeredUpperTicks centeredPrecision
    split
    · decide
    · exact (min_le_left _ _).trans (by decide)
  have main := scalar_le lo hi positive size first.2
  have rise := scalar_le lo hi (by decide : 0<centeredPrecision) ticks (difference_le lo hi first next)
  have fall := scalar_le lo hi (p:=1) (q:=12001) (by decide) (by decide) (difference_le lo hi next first)
  simp only [Nat.mul_one] at fall
  unfold centeredFee mix at *
  push_cast
  linarith only [main,rise,fall]

private theorem sum_mix_le {α : Type*} (s : Finset α) {t : ℝ}
    {a b c f : α → ℕ} {slack : ℕ}
    (point : ∀ j∈s, (f j:ℝ) ≤ mix t (a j) (b j) (c j)+slack) :
    ((∑ j∈s,f j:ℕ):ℝ) ≤ mix t (∑ j∈s,a j) (∑ j∈s,b j) (∑ j∈s,c j)+slack*s.card := by
  rw [Nat.cast_sum]
  apply (sum_le_sum point).trans
  unfold mix
  simp only [sum_add_distrib,←mul_sum,Nat.cast_sum,sum_const,nsmul_eq_mul]
  rw [mul_comm (s.card:ℝ)]

private theorem fourFees_mix {a b c f : ℕ → ℕ} {t : ℝ} (lo : 0≤t) (hi : t≤1)
    (bounds : ∀ k, near t (a k) (b k) (c k) (f k)) (k : ℕ) :
    (fourFees f k:ℝ) ≤ mix t (fourFees a k) (fourFees b k) (fourFees c k)+1 := by
  have bound (d : ℕ) (member : d<4) (g : ℕ → ℕ) : g (k+d) ≤ fourFees g k := by
    interval_cases d
    · simp [fourFees]
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have cell (d : ℕ) (member : d<4) :
      (f (k+d):ℝ) ≤ mix t (fourFees a k) (fourFees b k) (fourFees c k)+1 := by
    apply (bounds (k+d)).2.trans
    unfold mix
    gcongr <;> exact_mod_cast bound d member _
  conv_lhs => unfold fourFees
  simp only [Nat.cast_max,max_le_iff]
  exact ⟨⟨by simpa only [Nat.add_zero] using cell 0 (by decide),cell 1 (by decide)⟩,
    ⟨cell 2 (by decide),cell 3 (by decide)⟩⟩

/-- All head charges through score 8191. The seam at 8192 has a separate tail price. -/
def headPrefix (f : ℕ → ℕ) : ℕ :=
  lowWord f+middleWord f+∑ j∈range 4992,centeredFee (3200+j) (f (3200+j)) (f (3200+j+1))

private theorem span_mass_mono {a b c d : ℕ} (left : c≤a) (right : b≤d)
    (bins : List ReciprocalBin) : (span a b bins).2≤(span c d bins).2 := by
  induction bins with
  | nil => rfl
  | cons h rest ih =>
    by_cases selected : a≤h.score ∧ h.score<b
    · have larger : c≤h.score ∧ h.score<d := ⟨left.trans selected.1,selected.2.trans_le right⟩
      simpa only [span,ite_eq_left selected,ite_eq_left larger] using Nat.add_le_add_right ih h.mass
    · by_cases larger : c≤h.score ∧ h.score<d
      · simpa only [span,ite_eq_right selected,ite_eq_left larger] using ih.trans (Nat.le_add_right _ _)
      · simpa only [span,ite_eq_right selected,ite_eq_right larger] using ih

private theorem lowMass (j : Fin 1216) : (numbers (cut₁+j.val) (cut₁+j.val+1)).2≤2^70 := by
  have large : (numbers 1600 2816).2≤2^70 := by decide +kernel
  have limit := j.isLt
  unfold numbers at large ⊢
  exact (span_mass_mono (by unfold cut₁; omega) (by unfold cut₁; omega) _).trans large

private theorem middleMass : ∀ j : Fin 96, (recorded j.val).upper≤2^70 := by decide +kernel

private theorem bankPrefix_mix {a b c f : ℕ → ℕ} {t : ℝ} (lo : 0≤t) (hi : t≤1)
    (bounds : ∀ k, near t (a k) (b k) (c k) (f k)) :
    ((lowWord f+middleWord f:ℕ):ℝ) ≤
      mix t (lowWord a+middleWord a) (lowWord b+middleWord b) (lowWord c+middleWord c)+2624 := by
  have lowBound : (lowWord f:ℝ) ≤ mix t (lowWord a) (lowWord b) (lowWord c)+2432 := by
    let cost (g : ℕ → ℕ) (j : ℕ) := up (g (cut₁+j)*(numbers (cut₁+j) (cut₁+j+1)).2) (2^70)
    have charge := sum_mix_le (t:=t) (a:=cost a) (b:=cost b) (c:=cost c) (f:=cost f) (slack:=2)
      (range 1216) (fun j member => scalar_le lo hi (by decide)
        (lowMass ⟨j,mem_range.mp member⟩) (bounds _).2)
    norm_num [lowWord,cost,cut₁,cut₂] at charge ⊢
    exact charge
  have middleBound : (middleWord f:ℝ) ≤ mix t (middleWord a) (middleWord b) (middleWord c)+192 := by
    let cost (g : ℕ → ℕ) (j : ℕ) := up (fourFees g (scoreAt j)*(recorded j).upper) (2^70)
    have charge := sum_mix_le (t:=t) (a:=cost a) (b:=cost b) (c:=cost c) (f:=cost f) (slack:=2)
      (range 96) (fun j member => scalar_le lo hi (by decide)
        (middleMass ⟨j,mem_range.mp member⟩) (fourFees_mix lo hi bounds _))
    norm_num [middleWord,cost] at charge ⊢
    exact charge
  unfold mix at *
  push_cast
  nlinarith only [lowBound,middleBound]

private theorem headPrefix_mix {a b c f : ℕ → ℕ} {t : ℝ} (lo : 0≤t) (hi : t≤1)
    (bounds : ∀ k, near t (a k) (b k) (c k) (f k)) :
    (headPrefix f:ℝ) ≤ mix t (headPrefix a) (headPrefix b) (headPrefix c)+32576 := by
  have bank := bankPrefix_mix lo hi bounds
  have lateBound := sum_mix_le (t:=t) (slack:=6) (range 4992)
    (fun j _ => centeredFee_mix (show 3200≤3200+j by omega) lo hi (bounds (3200+j)) (bounds (3200+j+1)))
  simp only [card_range,Nat.cast_ofNat] at lateBound
  unfold headPrefix mix at *
  push_cast at bank lateBound ⊢
  nlinarith only [bank,lateBound]

def chordFees (span position : ℕ) (a b correction : ℕ → ℕ) (k : ℕ) : ℕ :=
  up ((span-position)*a k+position*b k) span+correction k

private theorem cost_of_chord {cost : (ℕ → ℕ) → ℕ} {padding : ℕ}
    (mix_bound : ∀ {a b c f : ℕ → ℕ} {t : ℝ}, 0≤t → t≤1 →
      (∀ k, near t (a k) (b k) (c k) (f k)) → (cost f:ℝ) ≤ mix t (cost a) (cost b) (cost c)+padding)
    {span position : ℕ} (positive : 0 < span) (within : position ≤ span) (a b correction : ℕ → ℕ) :
    cost (chordFees span position a b correction) ≤
      up ((span-position)*cost a+position*cost b) span+cost correction+padding := by
  let t := (position:ℝ)/span
  have spanPos : (0:ℝ)<span := by exact_mod_cast positive
  have lo : 0≤t := div_nonneg (by positivity) spanPos.le
  have hi : t≤1 := (div_le_one spanPos).mpr (by exact_mod_cast within)
  have interpolation (x y z : ℕ) : mix t x y z = (((span-position)*x+position*y:ℕ):ℝ)/span+z := by
    unfold mix t
    push_cast [Nat.cast_sub within]
    field_simp [spanPos.ne']
  have result := mix_bound lo hi (f:=chordFees span position a b correction) (a:=a) (b:=b) (c:=correction)
    (fun k => by
      unfold near chordFees
      rw [interpolation]
      have lower := up_real ((span-position)*a k+position*b k) span positive
      have upper := up_le_div_add_one ((span-position)*a k+position*b k) span positive
      constructor <;> push_cast at lower upper ⊢ <;> linarith only [lower,upper])
  apply (Nat.cast_le (α:=ℝ)).mp
  have ceilBound := up_real ((span-position)*cost a+position*cost b) span positive
  rw [interpolation] at result
  push_cast at result ceilBound ⊢
  linarith only [result,ceilBound]

theorem headPrefix_of_chord {span position : ℕ} (positive : 0 < span) (within : position ≤ span)
    (a b correction : ℕ → ℕ) :
    headPrefix (chordFees span position a b correction) ≤
      up ((span-position)*headPrefix a+position*headPrefix b) span+headPrefix correction+32576 :=
  cost_of_chord (padding:=32576) (fun lo hi bounds => headPrefix_mix lo hi bounds) positive within a b correction

theorem headDebit_eq_prefix_seam (i : Fin 416) (f : ℕ → ℕ) :
    headDebit i f=headPrefix f+centeredFee 8192 (f 8192) (rowFee i 8193) := by
  have initial (k : ℕ) (before : k<8193) : combinedFees i f k=f k := by simp [combinedFees,before]
  have low : lowWord (combinedFees i f)=lowWord f := by
    unfold lowWord
    apply sum_congr rfl
    intro j member
    rw [initial _ (by have inside := mem_range.mp member; unfold cut₁ cut₂ at *; omega)]
  have middle : middleWord (combinedFees i f)=middleWord f := by
    unfold middleWord
    apply sum_congr rfl
    intro j member
    have before (d : ℕ) (small : d<4) : scoreAt j+d<8193 := by
      have inside := mem_range.mp member
      unfold scoreAt
      omega
    simp only [fourFees,initial _ (by simpa using before 0 (by decide)),
      initial _ (before 1 (by decide)),initial _ (before 2 (by decide)),initial _ (before 3 (by decide))]
  have late : (∑ j∈range 4992,centeredFee (3200+j) (combinedFees i f (3200+j))
      (combinedFees i f (3200+j+1))) = ∑ j∈range 4992,centeredFee (3200+j) (f (3200+j)) (f (3200+j+1)) := by
    apply sum_congr rfl
    intro j member
    have inside := mem_range.mp member
    rw [initial _ (by omega),initial _ (by omega)]
  unfold headDebit headPrefix
  rw [low,middle,show (4993:ℕ)=4992+1 by decide,sum_range_succ,late,←add_assoc]
  simp [combinedFees]

theorem headDebit_of_chord (i : Fin 416) {span position : ℕ} (positive : 0<span) (within : position ≤ span)
    (a b correction : ℕ → ℕ) :
    let fees := chordFees span position a b correction
    headDebit i fees ≤ up ((span-position)*headPrefix a+position*headPrefix b) span+
      headPrefix correction+32576+centeredFee 8192 (fees 8192) (rowFee i 8193) := by
  dsimp only
  rw [headDebit_eq_prefix_seam]
  exact Nat.add_le_add_right (headPrefix_of_chord positive within a b correction) _

#print axioms scalar_le
#print axioms centeredFee_mix
#print axioms headPrefix_of_chord
#print axioms headDebit_of_chord

end OppermannP2.HalfTerminalQuadratic.CompressedTail
