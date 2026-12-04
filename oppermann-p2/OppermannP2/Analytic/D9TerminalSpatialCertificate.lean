import OppermannP2.Analytic.D9TerminalSpatial

/-! Reusable numeric and height readouts for terminal spatial certificates. -/

namespace OppermannP2.D9Terminal

open Finset Real BrunBudget HighMarkedRosser
open LegendreP2.DyadicPrimeMass (Theta4)
open HalfTable (halfTableVolume)
open BrunMarkedAdapter (sieveSign)
open D9TerminalFirst (RectangleChoice)
open private D9TerminalFirst.nonnegative from OppermannP2.Analytic.D9TerminalSpatial1837

noncomputable section

set_option Elab.async false
set_option maxRecDepth 6000

private def heightResidue (r : ℕ) : ℕ :=
  (#[8796093022208,6782714940073,5230188203118,4033026432885,
     3109888511976,2398051864491,1849150772654,1425890169699][r]?).getD 0

private theorem heightResidues_checked :
    ∀ r : Fin 8, PowerWord (-12*(r.val:ℤ)) 32 (heightResidue r.val) := by
  decide +kernel

/-- An outward integer word for `2 ^ (-3*d/8)` for any integer height increase. -/
def heightWord (d : ℕ) : ℕ :=
  scaleWord (heightResidue (d%8)) 1 (2^(3*(d/8)))

theorem heightWord_zero : heightWord 0 = unit := by decide +kernel

theorem heightWord_sound {L H : ℕ} (h : L ≤ H) :
    heightDecay (4*L) (4*H) ≤ value (heightWord (H-L)) := by
  let d := H-L
  let r := d%8
  let z := 2^(3*(d/8))
  have hr : r<8 := Nat.mod_lt _ (by decide)
  have partWord := powerWord_sound (by decide : 0<32) (heightResidues_checked ⟨r,hr⟩)
  have part : binaryPower (-3*(r:ℝ)/8) ≤ value (heightResidue r) := by
    convert partWord using 1
    congr 1
    push_cast
    ring
  have pot : (z:ℝ) = (2:ℝ)^(3*(d/8)) := by unfold z; push_cast; rfl
  have to_binary : heightDecay (4*L) (4*H) = binaryPower (-3*(r:ℝ)/8)/(z:ℝ) := by
    have split : (r:ℝ)+(8:ℝ)*(d/8:ℕ) = (H:ℝ)-L := by
      rw [← Nat.cast_sub h]
      have sum := Nat.mod_add_div d 8
      exact_mod_cast sum
    rw [pot,← Real.rpow_natCast]
    unfold heightDecay binaryPower
    rw [← Real.rpow_sub (by norm_num : (0:ℝ)<2)]
    congr 1
    push_cast
    linarith only [split]
  have zout : 0 < z := by unfold z; positivity
  calc
    _ = _ := to_binary
    _ ≤ value (heightResidue r)/(z:ℝ) := div_le_div_of_nonneg_right part (Nat.cast_nonneg _)
    _ = ((1:ℝ)/z)*value (heightResidue r) := by ring
    _ ≤ _ := by
      simpa only [Nat.cast_one,heightWord,d,r,z] using scaleWord_sound (heightResidue r) 1 z zout

open Lean Elab Term in
elab "terminalSpatialLevels% " height:num count:num : term => do
  let bytes ← IO.FS.readBinFile s!"data/terminal-{height.getNat}.levels"
  let n := count.getNat
  unless bytes.size = 2*n do throwError "invalid terminal level array length"
  return toExpr (Array.ofFn fun i : Fin n => bytes[2*i.val]!.toNat + 256*bytes[2*i.val+1]!.toNat)

open Lean Elab Term in
elab "terminalSpatialChoices% " height:num count:num : term => do
  let raw ← IO.FS.readFile s!"data/terminal-{height.getNat}.spatial.tsv"
  let lines := (raw.splitOn "\n").filter (· != "")
  unless lines.length = count.getNat do throwError "invalid terminal rectangle count"
  let rows ← lines.mapM fun line => do
    let words ← (line.splitOn "\t").mapM fun field =>
      match field.toNat? with
      | some n => pure n
      | none => throwError m!"invalid rectangle word {field}"
    unless words.length = 7 ∧ words[0]! < 4 do throwError "invalid terminal rectangle row"
    pure words.toArray
  return toExpr rows.toArray

def checkSpan (a : Anchor) (levels : ℕ → ℕ) (rows : ℕ → RectangleChoice) (start width : ℕ) : Bool :=
  (List.range width).all (fun k => decide (valid a (rows (start+k)) (start+k) (levels (start+k))))

theorem checkSpan_sound {a : Anchor} {levels : ℕ → ℕ} {rows : ℕ → RectangleChoice}
    {start width i : ℕ} (h : checkSpan a levels rows start width = true)
    (lo : start ≤ i) (hi : i < start+width) : valid a (rows i) i (levels i) := by
  have hmem : i-start ∈ List.range width := List.mem_range.mpr (by omega)
  have ok := List.all_eq_true.mp h (i-start) hmem
  simpa only [Nat.add_sub_of_le lo,decide_eq_true_eq] using ok

theorem combine_cost (f : ℕ → ℕ) {a b c u v : ℕ}
    (left : ∑ i∈Ico a b, f i = u) (right : ∑ i∈Ico b c, f i = v)
    (hab : a ≤ b) (hbc : b ≤ c) : ∑ i∈Ico a c, f i = u+v :=
  (sum_Ico_consecutive f hab hbc).symm.trans (congrArg₂ Nat.add left right)

structure SpatialCertificate (a : Anchor) where
  wide : 160 ≤ a.cutoff
  levels : ℕ → ℕ
  rows : ℕ → RectangleChoice
  checked : ∀ i∈a.bits, valid a (rows i) i (levels i)
  total : ℕ
  budget : (∑ i∈a.bits, spatialWord a (rows i) i) ≤ total

def SpatialCertificate.wordAt {a : Anchor} (cert : SpatialCertificate a) (H i : ℕ) : ℕ :=
  productWord (heightWord (H-a.height)) (spatialWord a (cert.rows i) i)

theorem SpatialCertificate.rectangle_word {a : Anchor} (cert : SpatialCertificate a) {n A H i : ℕ}
    (theta : Theta4) (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1))
    (height : a.height ≤ H) (score : (2:ℕ)^(4*H) ≤ (n^2+2*n)^4) (hi : i∈a.bits) :
    |halfTentRectangle n A (upperModuli a.cutoff (cert.levels i)) (primesInBit a i) sieveSign (weight a.mark)| ≤
      value (cert.wordAt H i)*halfTableVolume n a.cutoff := by
  refine (rectangle_sound theta cert.wide hn hA height score hi (cert.checked i hi)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (volume_nonneg a n)
  exact (mul_le_mul_of_nonneg_right (heightWord_sound height) (D9TerminalFirst.nonnegative _)).trans
    (productWord_sound _ _)

private theorem productWord_ceil (w x : ℕ) : (productWord w x:ℝ) ≤ (w:ℝ)*x/(unit:ℝ)+1 := by
  have hn : productWord w x * unit ≤ w*x+unit := by
    unfold productWord ceilDiv
    exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le ..)
  have hr : (productWord w x:ℝ) * (unit:ℝ) ≤ (w:ℝ)*x+unit := by exact_mod_cast hn
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<unit)).mpr at hr
  simpa only [add_div,div_self (by norm_num : (unit:ℝ)≠0)] using hr

/-- At most one outward word per selected bit is lost after the height factor. -/
theorem SpatialCertificate.sum_wordAt {a : Anchor} (cert : SpatialCertificate a) (H : ℕ) :
    ∑ i∈a.bits, cert.wordAt H i ≤
      productWord (heightWord (H-a.height)) cert.total+a.bits.card := by
  let w := heightWord (H-a.height)
  let f (i : ℕ) := spatialWord a (cert.rows i) i
  have num : (((∑ i∈a.bits, f i):ℕ):ℝ) ≤ cert.total := by exact_mod_cast cert.budget
  have unitp : (0:ℝ)<unit := by norm_num
  have scale : ((w:ℝ)*cert.total/(unit:ℝ)) ≤ productWord w cert.total := by
    have h := productWord_sound w cert.total
    unfold value at h
    calc
      _ = (((w:ℝ)/unit)*((cert.total:ℝ)/unit))*(unit:ℝ) := by field_simp [unitp.ne']
      _ ≤ ((productWord w cert.total:ℝ)/unit)*(unit:ℝ) := mul_le_mul_of_nonneg_right h unitp.le
      _ = _ := div_mul_cancel₀ _ unitp.ne' 
  have all : (((∑ i∈a.bits, productWord w (f i)):ℕ):ℝ) ≤
      (productWord w cert.total:ℝ)+a.bits.card := by
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ i∈a.bits, ((w:ℝ)*(f i)/(unit:ℝ)+1) := sum_le_sum (fun i _ => productWord_ceil w (f i))
      _ = (w:ℝ)*(((∑ i∈a.bits, f i):ℕ):ℝ)/(unit:ℝ)+a.bits.card := by
        rw [sum_add_distrib,←sum_div,←mul_sum,←Nat.cast_sum]
        simp
      _ ≤ _ := add_le_add ((div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left num (Nat.cast_nonneg _)) unitp.le).trans scale) le_rfl
  exact_mod_cast all

#print axioms heightWord_sound
#print axioms SpatialCertificate.rectangle_word
#print axioms SpatialCertificate.sum_wordAt

end
end OppermannP2.D9Terminal
