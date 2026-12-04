import OppermannP2.Analytic.AdaptiveD9BandPowers
import OppermannP2.Analytic.BrunPowerRegistry
import OppermannP2.Analytic.WeightedD6Budget
import OppermannP2.Analytic.WeightedBrunBudget
import OppermannP2.Analytic.WeightedMarkedD5
import OppermannP2.Analytic.AdaptiveD9BandPhysical

/-! Directed integer pricing with a real expression and an explicit rounding allowance. -/

namespace OppermannP2.BrunBudget

open Real

set_option Elab.async false

/-- `model` and `error` are measured in the same units as the integer word. -/
structure WordEnvelope (w : ℕ) (model error : ℝ) : Prop where
  nonnegative : 0 ≤ model
  below : model ≤ w
  above : (w:ℝ) ≤ model+error

private theorem unitPos : (0:ℝ)<unit := by norm_num [unit]

theorem PowerWord.tight_envelope {m : ℤ} {d w : ℕ} (dp : 0 < d) (wp : 0 < w)
    (upper : PowerWord m d w) (least : ¬PowerWord m d (w-1)) :
    WordEnvelope w ((unit:ℝ)*binaryPower ((m:ℝ)/d)) 1 := by
  have small : value (w-1) < binaryPower ((m:ℝ)/d) :=
    lt_of_not_ge (fun h => least (PowerWord.of_value dp h))
  have top := (le_div_iff₀ unitPos).mp (powerWord_sound dp upper)
  have prev := (div_lt_iff₀ unitPos).mp small
  rw [Nat.cast_sub wp] at prev
  have pos : 0 ≤ binaryPower ((m:ℝ)/d) := by unfold binaryPower; positivity
  exact ⟨mul_nonneg unitPos.le pos, by simpa only [mul_comm] using top,
    by push_cast at prev; linarith only [prev]⟩

theorem ceilDiv_envelope (n d : ℕ) (dp : 0 < d) :
    WordEnvelope (ceilDiv n d) ((n:ℝ)/d) 1 := by
  have positive : (0:ℝ)<d := by exact_mod_cast dp
  refine ⟨by positivity,?_,?_⟩
  · apply (div_le_iff₀ positive).mpr
    have bound := (ceilDiv_le_iff_le_mul dp).mp (le_refl (n ⌈/⌉ d))
    rw [Nat.mul_comm] at bound
    exact_mod_cast bound
  · have nBound : ceilDiv n d*d ≤ n+d := (Nat.div_mul_le_self (n+d-1) d).trans (Nat.sub_le ..)
    have cast : (ceilDiv n d:ℝ)*d ≤ n+d := by exact_mod_cast nBound
    have rise := (le_div_iff₀ positive).mpr cast
    simpa only [add_div,div_self positive.ne'] using rise

theorem WordEnvelope.add {a b : ℕ} {x y e f : ℝ} (u : WordEnvelope a x e) (v : WordEnvelope b y f) :
    WordEnvelope (a+b) (x+y) (e+f) := by
  refine ⟨add_nonneg u.nonnegative v.nonnegative,?_ ,?_⟩
  · exact_mod_cast add_le_add u.below v.below
  · push_cast
    linarith only [u.above,v.above]

theorem WordEnvelope.scaled {w : ℕ} {x e : ℝ} (item : WordEnvelope w x e) (c d : ℕ) (dp : 0 < d) :
    WordEnvelope (scaleWord w c d) (x*((c:ℝ)/d)) (e*((c:ℝ)/d)+1) := by
  have raw := ceilDiv_envelope (w*c) d dp
  have factor : 0 ≤ (c:ℝ)/d := by positivity
  have min := mul_le_mul_of_nonneg_right item.below factor
  have max := mul_le_mul_of_nonneg_right item.above factor
  have rounded : WordEnvelope (scaleWord w c d) ((w:ℝ)*((c:ℝ)/d)) 1 := by
    simpa only [scaleWord,Nat.cast_mul,mul_div_assoc] using raw
  exact ⟨mul_nonneg item.nonnegative factor,min.trans rounded.below,
    rounded.above.trans (by rw [add_mul] at max; linarith only [max])⟩

theorem WordEnvelope.product_constant {w : ℕ} {x e : ℝ} (item : WordEnvelope w x e) (c : ℕ) :
    WordEnvelope (productWord w c) (x*((c:ℝ)/unit)) (e*((c:ℝ)/unit)+1) := by
  exact item.scaled c unit (by decide)

theorem WordEnvelope.constant_product {w : ℕ} {x e : ℝ} (item : WordEnvelope w x e) (c : ℕ) :
    WordEnvelope (productWord c w) (x*((c:ℝ)/unit)) (e*((c:ℝ)/unit)+1) := by
  rw [show productWord c w=productWord w c by unfold productWord; rw [Nat.mul_comm]]
  exact item.product_constant c

private theorem upperRoot_envelope (w : ℕ) : WordEnvelope (upperRoot w) (sqrt w) 1 := by
  let r := w.sqrt
  have lower : (r:ℝ) ≤ sqrt w := by
    apply (le_sqrt (by positivity : (0:ℝ) ≤ r) (Nat.cast_nonneg w)).mpr
    exact_mod_cast Nat.sqrt_le' w
  have upper : sqrt w ≤ (r:ℝ)+1 := by
    apply (sqrt_le_left (by positivity : (0:ℝ) ≤ (r:ℝ)+1)).mpr
    exact_mod_cast (Nat.lt_succ_sqrt' w).le
  change WordEnvelope (if r^2<w then r+1 else r) (sqrt w) 1
  split_ifs with h
  · refine ⟨sqrt_nonneg _,?_,?_⟩
    · simpa only [Nat.cast_add,Nat.cast_one] using upper
    · simpa only [Nat.cast_add,Nat.cast_one] using add_le_add_left lower (1:ℝ)
  · refine ⟨sqrt_nonneg _,?_ ,lower.trans (le_add_of_nonneg_right zero_le_one)⟩
    apply (sqrt_le_left (Nat.cast_nonneg r)).mpr
    exact_mod_cast Nat.le_of_not_gt h

private theorem sqrt_square_sum_growth {x y z e f g : ℝ}
    (xp : 0 ≤ x) (yp : 0 ≤ y) (zp : 0 ≤ z) (ep : 0 ≤ e) (fp : 0 ≤ f) (gp : 0 ≤ g) :
    sqrt ((x+e)^2+(y+f)^2+(z+g)^2) ≤ sqrt (x^2+y^2+z^2)+e+f+g := by
  let root := sqrt (x^2+y^2+z^2)
  have rootSq : root^2=x^2+y^2+z^2 := sq_sqrt (by positivity)
  have root0 : 0 ≤ root := sqrt_nonneg _
  have hx : x≤root := (le_sqrt xp (by positivity)).mpr (by nlinarith only [sq_nonneg y, sq_nonneg z])
  have hy : y≤root := (le_sqrt yp (by positivity)).mpr (by nlinarith only [sq_nonneg x, sq_nonneg z])
  have hz : z≤root := (le_sqrt zp (by positivity)).mpr (by nlinarith only [sq_nonneg x, sq_nonneg y])
  have ex := mul_le_mul_of_nonneg_right hx ep
  have fy := mul_le_mul_of_nonneg_right hy fp
  have gz := mul_le_mul_of_nonneg_right hz gp
  apply (sqrt_le_left (by positivity : 0 ≤ root+e+f+g)).mpr
  nlinarith only [rootSq,ex,fy,gz,mul_nonneg ep fp,mul_nonneg ep gp,mul_nonneg fp gp]

theorem WordEnvelope.norm3 {a b c : ℕ} {x y z e f g : ℝ}
    (u : WordEnvelope a x e) (v : WordEnvelope b y f) (w : WordEnvelope c z g) :
    WordEnvelope (upperRoot (a^2+b^2+c^2)) (sqrt (x^2+y^2+z^2)) (e+f+g+1) := by
  have ep : 0 ≤ e := by linarith only [u.below,u.above]
  have fp : 0 ≤ f := by linarith only [v.below,v.above]
  have gp : 0 ≤ g := by linarith only [w.below,w.above]
  have cap := upperRoot_envelope (a^2+b^2+c^2)
  push_cast at cap
  have small : x^2+y^2+z^2 ≤ (a:ℝ)^2+(b:ℝ)^2+(c:ℝ)^2 :=
    add_le_add (add_le_add (pow_le_pow_left₀ u.nonnegative u.below 2) (pow_le_pow_left₀ v.nonnegative v.below 2))
      (pow_le_pow_left₀ w.nonnegative w.below 2)
  have big : (a:ℝ)^2+(b:ℝ)^2+(c:ℝ)^2 ≤ (x+e)^2+(y+f)^2+(z+g)^2 :=
    add_le_add (add_le_add (pow_le_pow_left₀ (Nat.cast_nonneg a) u.above 2)
      (pow_le_pow_left₀ (Nat.cast_nonneg b) v.above 2)) (pow_le_pow_left₀ (Nat.cast_nonneg c) w.above 2)
  have grow := sqrt_square_sum_growth u.nonnegative v.nonnegative w.nonnegative ep fp gp
  have upper := (sqrt_le_sqrt big).trans grow
  refine ⟨sqrt_nonneg _,(sqrt_le_sqrt small).trans cap.below,?_⟩
  linarith only [cap.above,upper]

/-- A common bank accepts exactly the least upper words, so a lookup costs
at most one word of rounding in either parity. -/
def checkTightPowerRegistry (entries : Array PowerEntry) : Bool :=
  entries.toList.all fun entry => decide (0<entry.upper ∧ PowerWord entry.exponent 32 entry.upper ∧
    ¬ PowerWord entry.exponent 32 (entry.upper-1))

theorem tightPower_of_registry {entries : Array PowerEntry} {index w : ℕ} {m : ℤ}
    (checked : checkTightPowerRegistry entries=true) (found : entries[index]?=some ⟨m,w⟩) :
    WordEnvelope w ((unit:ℝ)*binaryPower ((m:ℝ)/32)) 1 := by
  have select : entries.toList[index]?=some ⟨m,w⟩ := by simpa only [Array.getElem?_toList] using found
  have listed := List.mem_of_getElem? select
  have legal : 0<w ∧ PowerWord m 32 w ∧ ¬PowerWord m 32 (w-1) :=
    of_decide_eq_true (List.all_eq_true.mp checked _ listed)
  exact PowerWord.tight_envelope (by decide) legal.1 legal.2.1 legal.2.2

/-- In the range used by the nonzero direct rectangles the quadratic
branch remains cheaper over the entire height band. -/
theorem direct_quadratic {m : ℤ} {linear quadratic : ℕ} (first : -224 ≤ m) (final : m ≤ -56)
    (a : WordEnvelope linear ((unit:ℝ)*binaryPower ((m:ℝ)/8)) 1)
    (b : WordEnvelope quadratic ((unit:ℝ)*binaryPower ((m:ℝ)/4)) 1) :
    scaleWord quadratic 152 99 ≤ linear := by
  let x := binaryPower ((m:ℝ)/8)
  have square : binaryPower ((m:ℝ)/4)=x*x := by
    unfold x binaryPower
    rw [←Real.rpow_add (by norm_num : (0:ℝ)<2)]
    congr 1
    ring
  have low : (2:ℝ)^(-28:ℝ) ≤ x := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
    have h : (-224:ℝ) ≤ m := by exact_mod_cast first
    linarith
  have high : x ≤ (2:ℝ)^(-7:ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
    have h : (m:ℝ) ≤ -56 := by exact_mod_cast final
    linarith
  have low_word : 32768 ≤ (unit:ℝ)*x := by
    have exactLower : (2:ℝ)^(-28:ℝ) = 1/(2:ℝ)^28 := by
      rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_ofNat,one_div]
    rw [exactLower] at low
    unfold unit
    norm_num at low ⊢
    linarith only [low]
  have small_x : x ≤ 1/128 := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_ofNat] at high
    norm_num at high ⊢
    exact high
  have xx : x*x ≤ x*(1/128) := mul_le_mul_of_nonneg_left small_x (by unfold x binaryPower; positivity)
  have scaled := b.scaled 152 99 (by decide)
  have control := scaled.above
  rw [square] at control
  have uxx := mul_le_mul_of_nonneg_left xx unitPos.le
  have good : (scaleWord quadratic 152 99:ℝ) ≤ (unit:ℝ)*x := by
    norm_num [unit] at control uxx low_word ⊢
    linarith only [control,uxx,low_word]
  exact_mod_cast good.trans a.below

theorem weightedD5_envelope {m : ℤ} {linear quadratic : ℕ} (i rho : ℕ)
    (first : -224 ≤ m) (final : m ≤ -56)
    (a : WordEnvelope linear ((unit:ℝ)*binaryPower ((m:ℝ)/8)) 1)
    (b : WordEnvelope quadratic ((unit:ℝ)*binaryPower ((m:ℝ)/4)) 1) :
    let factor := (productWord (WeightedMarkedRectangle.primeWord i) rho:ℝ)/unit
    WordEnvelope (WeightedMarkedD5.word i rho linear quadratic)
      (((unit:ℝ)*binaryPower ((m:ℝ)/4))*(152/99)*factor) ((152/99+1)*factor+1) := by
  have which := direct_quadratic first final a b
  unfold WeightedMarkedD5.word
  rw [min_eq_right which]
  simpa only [Nat.cast_ofNat,one_mul] using (b.scaled 152 99 (by decide)).constant_product
    (productWord (WeightedMarkedRectangle.primeWord i) rho)

/-- The height-dependent part of a weighted D6 word is a positive linear
combination of three power words. Density and all roots are fixed. -/
noncomputable def weightedD6Model (density left right : ℕ) (x y z : ℝ) : ℝ :=
  let O := (upperRoot (productWord left right*unit):ℝ)/unit
  let R := (upperRoot (density*unit):ℝ)/unit
  let S := (upperRoot (upperRoot (density*unit)*unit):ℝ)/unit
  (x*(255/100)+(y*(66/10))*R+(z*(2782/100))*S)*O*(80/100)

noncomputable def weightedD6Slack (density left right : ℕ) (e f g : ℝ) : ℝ :=
  let O := (upperRoot (productWord left right*unit):ℝ)/unit
  let R := (upperRoot (density*unit):ℝ)/unit
  let S := (upperRoot (upperRoot (density*unit)*unit):ℝ)/unit
  let E := (e*(255/100)+1)+((f*(66/10)+1)*R+1)+((g*(2782/100)+1)*S+1)
  (E*O+1)*(80/100)+1

theorem weightedD6_envelope {powers : Powers} {x y z e f g : ℝ}
    (d : WordEnvelope powers.diagonal x e) (p : WordEnvelope powers.positive y f)
    (n : WordEnvelope powers.negative z g) (density left right : ℕ) :
    WordEnvelope (WeightedD6Budget.word powers density left right)
      (weightedD6Model density left right x y z) (weightedD6Slack density left right e f g) := by
  let root := upperRoot (density*unit)
  let outer := upperRoot (productWord left right*unit)
  have dd := d.scaled 255 100 (by decide)
  have pp := (p.scaled 66 10 (by decide)).constant_product root
  have nn := (n.scaled 2782 100 (by decide)).constant_product (upperRoot (root*unit))
  have envelope := (((dd.add pp).add nn).constant_product outer).scaled 80 100 (by decide)
  simpa only [weightedD6Model,weightedD6Slack,WeightedD6Budget.word,root,outer,Nat.cast_ofNat] using envelope

/-- The weighted D7 word uses a Euclidean norm of three powered modes.
All prefactors and lag densities remain fixed within a parity. -/
noncomputable def weightedD7Model (length pos neg left right : ℕ) (x y z : ℝ) : ℝ :=
  let L := (upperRoot ((unit+length)*unit):ℝ)/unit
  let O := (upperRoot (productWord left right*unit):ℝ)/unit
  let R := (upperRoot (pos*unit):ℝ)/unit
  let S := (upperRoot (neg*unit):ℝ)/unit
  sqrt ((x*(255/100))^2+(y*R*(972/100))^2+(z*S*(2620/100))^2)*L*O*(77/100)

noncomputable def weightedD7Slack (length pos neg left right : ℕ) (e f g : ℝ) : ℝ :=
  let L := (upperRoot ((unit+length)*unit):ℝ)/unit
  let O := (upperRoot (productWord left right*unit):ℝ)/unit
  let R := (upperRoot (pos*unit):ℝ)/unit
  let S := (upperRoot (neg*unit):ℝ)/unit
  let E := (e*(255/100)+1)+((f*R+1)*(972/100)+1)+((g*S+1)*(2620/100)+1)+1
  (((E*L+1)*O+1)*(77/100)+1)

theorem weightedD7_envelope {powers : Powers} {x y z e f g : ℝ}
    (d : WordEnvelope powers.diagonal x e) (p : WordEnvelope powers.positive y f)
    (n : WordEnvelope powers.negative z g) (pos neg left right : ℕ) :
    WordEnvelope (WeightedBrunBudget.word powers pos neg left right)
      (weightedD7Model powers.lengthRatio pos neg left right x y z)
      (weightedD7Slack powers.lengthRatio pos neg left right e f g) := by
  let len := upperRoot ((unit+powers.lengthRatio)*unit)
  let outer := upperRoot (productWord left right*unit)
  have dd := d.scaled 255 100 (by decide)
  have pp := (p.constant_product (upperRoot (pos*unit))).scaled 972 100 (by decide)
  have nn := (n.constant_product (upperRoot (neg*unit))).scaled 2620 100 (by decide)
  have budget := ((dd.norm3 pp nn).constant_product len).constant_product outer
  simpa only [weightedD7Model,weightedD7Slack,WeightedBrunBudget.word,markedRectangleWord,rectangleWord,len,outer,Nat.cast_ofNat] using
    budget.scaled 77 100 (by decide)

theorem WordEnvelope.sum {ι : Type*} (s : Finset ι) (w : ι→ℕ) (x e : ι→ℝ)
    (terms : ∀ i∈s, WordEnvelope (w i) (x i) (e i)) :
    WordEnvelope (∑ i∈s,w i) (∑ i∈s,x i) (∑ i∈s,e i) := by
  refine ⟨Finset.sum_nonneg (fun i live => (terms i live).nonnegative),?_,?_⟩
  · rw [Nat.cast_sum]
    exact Finset.sum_le_sum (fun i live => (terms i live).below)
  · rw [Nat.cast_sum,←Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i live => (terms i live).above)

/-- Clearing the trim from a weighted mark also clears its exact denominator.
The two directed divisions contribute at most `Y*(w/unit+1)`. -/
theorem WordEnvelope.clear_cap {w Y u : ℕ} {x e : ℝ} (item : WordEnvelope w x e)
    (yp : 0 < Y) :
    WordEnvelope (Y*productWord (fractionWord (Y-u) Y) w) (((Y-u:ℕ):ℝ)*x)
      (((Y-u:ℕ):ℝ)*e+(Y:ℝ)*((w:ℝ)/unit+1)) := by
  let d := Y-u
  let cap := fractionWord d Y
  let out := productWord cap w
  have yPos : (0:ℝ)<Y := by exact_mod_cast yp
  have factor : 0 ≤ (w:ℝ)/unit := by positivity
  have model : WordEnvelope cap ((d:ℝ)*(unit:ℝ)/Y) 1 := by
    simpa only [cap,fractionWord,Nat.cast_mul] using ceilDiv_envelope (d*unit) Y yp
  have price : WordEnvelope out ((cap:ℝ)*(w:ℝ)/unit) 1 := by
    simpa only [out,productWord,Nat.cast_mul] using ceilDiv_envelope (cap*w) unit (by decide)
  have lower := (div_le_iff₀ yPos).mp model.below
  have upper_ratio : (cap:ℝ) ≤ ((d:ℝ)*unit+Y)/Y := by
    rw [add_div,div_self yPos.ne']
    exact model.above
  have upper := (le_div_iff₀ yPos).mp upper_ratio
  have lo : (d:ℝ)*x ≤ (Y:ℝ)*out := by
    calc
      _ ≤ (d:ℝ)*w := mul_le_mul_of_nonneg_left item.below (Nat.cast_nonneg _)
      _ = ((d:ℝ)*unit)*((w:ℝ)/unit) := by field_simp [unitPos.ne']
      _ ≤ ((cap:ℝ)*Y)*((w:ℝ)/unit) := mul_le_mul_of_nonneg_right lower factor
      _ = (Y:ℝ)*((cap:ℝ)*w/unit) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left price.below yPos.le
  have hi : (Y:ℝ)*out ≤ (d:ℝ)*x+((d:ℝ)*e+(Y:ℝ)*((w:ℝ)/unit+1)) := by
    calc
      _ ≤ (Y:ℝ)*((cap:ℝ)*w/unit+1) := mul_le_mul_of_nonneg_left price.above yPos.le
      _ = ((cap:ℝ)*Y)*((w:ℝ)/unit)+Y := by ring
      _ ≤ ((d:ℝ)*unit+Y)*((w:ℝ)/unit)+Y := add_le_add_left (mul_le_mul_of_nonneg_right upper factor) _
      _ = (d:ℝ)*w+(Y:ℝ)*((w:ℝ)/unit+1) := by field_simp [unitPos.ne']; ring
      _ ≤ _ := by
        have main := mul_le_mul_of_nonneg_left item.above (Nat.cast_nonneg (α:=ℝ) d)
        linarith only [main]
  exact ⟨mul_nonneg (Nat.cast_nonneg _) item.nonnegative,by simpa only [Nat.cast_mul] using lo,
    by simpa only [Nat.cast_mul] using hi⟩

private theorem cast_int_toNat (x : ℤ) : (x.toNat:ℝ)=max 0 (x:ℝ) := by
  rcases le_total 0 x with positive | negative
  · rw [max_eq_right (by exact_mod_cast positive)]
    exact_mod_cast Int.toNat_of_nonneg positive
  · have real_negative : (x:ℝ) ≤ 0 := by exact_mod_cast negative
    simp only [Int.toNat_of_nonpos negative,Nat.cast_zero,max_eq_left real_negative]

/-- Clearing a signed harmonic debit leaves a positive part of an affine
function. One subtracted floor and one product ceiling are charged. -/
theorem clear_harmonic (C : ℤ) (N factor Y : ℕ) (yp : 0 < Y) :
    let affine := (Y:ℝ)*(C:ℝ)-(N:ℝ)/4
    WordEnvelope (Y*productWord (C-(N/(4*Y):ℕ):ℤ).toNat factor)
      (max 0 affine*((factor:ℝ)/unit)) ((Y:ℝ)*((factor:ℝ)/unit+1)) := by
  let F := N/(4*Y)
  let raw := (C-(F:ℤ)).toNat
  let affine := (Y:ℝ)*(C:ℝ)-(N:ℝ)/4
  have yP : (0:ℝ)<Y := by exact_mod_cast yp
  have floored := AdaptiveD9BandPhysical.floor_cleared (N:=N) (D:=4) (Y:=Y) (by decide) yp
  have ordered : (Y:ℝ)*(F:ℝ) ≤ (N:ℝ)/4 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    have main : (F:ℝ)*(4*Y:ℕ) ≤ N := by exact_mod_cast Nat.div_mul_le_self N (4*Y)
    push_cast at main
    linarith only [main]
  have rawValue : (Y:ℝ)*(raw:ℝ) = max 0 ((Y:ℝ)*(C:ℝ)-(Y:ℝ)*F) := by
    change (Y:ℝ)*((C-(F:ℤ)).toNat:ℝ) = _
    rw [cast_int_toNat,Int.cast_sub,Int.cast_natCast,mul_max_of_nonneg _ _ yP.le,mul_zero,mul_sub]
  have lo : max 0 affine ≤ (Y:ℝ)*(raw:ℝ) := by
    rw [rawValue]
    exact max_le_max le_rfl (sub_le_sub_left ordered _)
  have hi : (Y:ℝ)*(raw:ℝ) ≤ max 0 affine+Y := by
    rw [rawValue]
    apply max_le (add_nonneg (le_max_left ..) yP.le)
    have bound : (Y:ℝ)*(C:ℝ)-(Y:ℝ)*F ≤ affine+Y := by dsimp [affine,F]; linarith only [floored]
    exact bound.trans (add_le_add_left (le_max_right ..) _)
  have factorPos : 0 ≤ (factor:ℝ)/unit := by positivity
  have rounded : WordEnvelope (productWord raw factor) ((raw:ℝ)*((factor:ℝ)/unit)) 1 := by
    simpa only [productWord,Nat.cast_mul,mul_div_assoc] using ceilDiv_envelope (raw*factor) unit (by decide)
  have lower := (mul_le_mul_of_nonneg_right lo factorPos).trans
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left rounded.below yP.le)
  have upper : (Y:ℝ)*productWord raw factor ≤ max 0 affine*((factor:ℝ)/unit)+(Y:ℝ)*((factor:ℝ)/unit+1) := by
    have top := mul_le_mul_of_nonneg_left rounded.above yP.le
    have side := mul_le_mul_of_nonneg_right hi factorPos
    rw [mul_add,←mul_assoc,mul_one] at top
    rw [add_mul] at side
    rw [mul_add,mul_one]
    linarith only [top,side]
  exact ⟨mul_nonneg (le_max_left ..) factorPos, by simpa only [Nat.cast_mul] using lower,
    by simpa only [Nat.cast_mul] using upper⟩

#print axioms PowerWord.tight_envelope
#print axioms WordEnvelope.scaled
#print axioms WordEnvelope.product_constant
#print axioms WordEnvelope.norm3
#print axioms tightPower_of_registry
#print axioms direct_quadratic
#print axioms weightedD5_envelope
#print axioms weightedD6_envelope
#print axioms weightedD7_envelope
#print axioms WordEnvelope.sum
#print axioms WordEnvelope.clear_cap
#print axioms clear_harmonic

end OppermannP2.BrunBudget
