import JointPivotHarmonicNumeric988
import JointPivotColumnBand1000

/-! Every reusable quote is addressed by its actual loss representative. -/

namespace OppermannP2.JointPivotHarmonicNumeric988

open JointPivotColumnBand1000 (lossRepresentative)

theorem shape_coordinates (mode : Bool) {k l : ℕ} (hk : k < shortCells mode) (hl : l < nearCells) :
    let code := shapeCode mode k l
    code < shapeCount mode ∧ shapePosition mode code=lossRepresentative k l := by
  let K := shortCells mode
  have kK : k<K := hk
  have A : l<24 := hl
  by_cases h : l<3
  · by_cases first : l=0 ∨ 3≤k
    · have code : shapeCode mode k l=k := by simp [shapeCode,h,first]
      dsimp only
      rw [code]
      refine ⟨by unfold shapeCount; omega,?_⟩
      unfold shapePosition lossRepresentative
      rw [ite_eq_left hk,ite_eq_left h]
      rcases first with eq|large
      · simp [eq]
      · simp [large]
    · have kSmall : k<3 := by omega
      have l0 : 0<l := by omega
      have code : shapeCode mode k l=K+3*(l-1)+k := by simp [shapeCode,h,first,K]
      have lb : ¬K+3*(l-1)+k<K := by omega
      have ub : K+3*(l-1)+k<K+6 := by omega
      have read : K+3*(l-1)+k-K=3*(l-1)+k := by omega
      dsimp only
      rw [code]
      refine ⟨by unfold shapeCount; omega,?_⟩
      unfold shapePosition lossRepresentative
      rw [ite_eq_right lb,ite_eq_left ub,ite_eq_left h,ite_eq_right (by omega : ¬ 3≤k),read]
      apply Prod.ext <;> simp only <;> omega
  · by_cases fit : l≤k+3
    · have code : shapeCode mode k l=K+6+(k+3-l) := by simp [shapeCode,h,fit,K]
      have lb : ¬K+6+(k+3-l)<K := by omega
      have lb' : ¬K+6+(k+3-l)<K+6 := by omega
      have ub : K+6+(k+3-l)<2*K+6 := by omega
      have read : K+6+(k+3-l)-(K+6)=k+3-l := by omega
      dsimp only
      rw [code]
      refine ⟨by unfold shapeCount; omega,?_⟩
      unfold shapePosition lossRepresentative
      rw [ite_eq_right lb,ite_eq_right lb',ite_eq_left ub,ite_eq_right h,read,
        max_eq_left (by omega : l-k≤3)]
    · have code : shapeCode mode k l=2*K+6+(l-k-4) := by simp [shapeCode,h,fit,K]
      have lb : ¬2*K+6+(l-k-4)<K := by omega
      have lb' : ¬2*K+6+(l-k-4)<K+6 := by omega
      have lb'' : ¬2*K+6+(l-k-4)<2*K+6 := by omega
      have read : 2*K+6+(l-k-4)-(2*K+6)+4=l-k := by omega
      dsimp only
      rw [code]
      refine ⟨by unfold shapeCount; omega,?_⟩
      unfold shapePosition lossRepresentative
      rw [ite_eq_right lb,ite_eq_right lb',ite_eq_right lb'',ite_eq_right h,read,
        max_eq_right (by omega : 3≤l-k),show k+3-l=0 by omega]

theorem area_shape_at (mode : Bool) {k : ℕ} (hk : k<shortCells mode) :
    k<shapeCount mode ∧ shapePosition mode k=(k,0) := by
  refine ⟨by unfold shapeCount; omega,?_⟩
  simp [shapePosition,hk]

theorem width_at_area (k : ℕ) : widthQ k 0=wideWidth k := by
  have nn : (0:ℚ)≤k := Nat.cast_nonneg k
  unfold widthQ wideWidth
  norm_num
  linarith only [nn]

private theorem area_width {k l : ℕ} (hl : 3 ≤ l) :
    widthQ k l = max ((1.000456-1)*0.55) ((1.000456-1)*0.55+((k : ℚ)-l+3)/988) := by
  have lr : (3 : ℚ) ≤ l := by exact_mod_cast hl
  unfold widthQ
  dsimp only
  rw [max_eq_right (show 0 ≤ (l : ℚ)-2-((1.000456-1)*0.55)*988 by linarith only [lr])]
  congr 1
  ring

theorem shape_data (mode : Bool) (k l : ℕ) :
    let p := lossRepresentative k l
    widthQ k l = widthQ p.1 p.2 ∧ longStart mode k l = longStart mode p.1 p.2 := by
  dsimp only [lossRepresentative]
  by_cases small : l < 3
  · rw [ite_eq_left small]
    by_cases short : 3 ≤ k
    · rw [ite_eq_left short,width_at_area]
      have lq : (l : ℚ) ≤ 2 := by exact_mod_cast (show l ≤ 2 by omega)
      have kq : (3 : ℚ) ≤ k := by exact_mod_cast short
      have same : widthQ k l = wideWidth k := by
        unfold widthQ wideWidth
        dsimp only
        have r : (l : ℚ)-2-((1.000456-1)*0.55)*988 ≤ 0 := by linarith only [lq]
        rw [max_eq_left r,sub_zero,max_eq_right]
        have k0 : (0 : ℚ) ≤ k := Nat.cast_nonneg k
        linarith only [k0]
      refine ⟨same,?_⟩
      unfold longStart
      rw [min_eq_left (by linarith only [lq,kq] : (0 : ℚ) ≤ (k : ℚ)-l-1),
        min_eq_left (by norm_num only [Nat.cast_zero]; linarith only [kq] : (0 : ℚ) ≤ (k : ℚ)-(0 : ℕ)-1)]
    · simp [short]
  · rw [ite_eq_right small]
    let u := k+3-l
    let v := max 3 (l-k)
    have diff : (k : ℤ)-l=(u : ℤ)-v := by
      unfold u v
      by_cases fit : l ≤ k+3
      · rw [max_eq_left (show l-k ≤ 3 by omega)]
        omega
      · rw [max_eq_right (show 3 ≤ l-k by omega)]
        omega
    have eq : (k : ℚ)-(l : ℚ)=(u : ℚ)-(v : ℚ) := by exact_mod_cast diff
    change widthQ k l = widthQ u v ∧ longStart mode k l = longStart mode u v
    refine ⟨?_,?_⟩
    · rw [area_width (by omega : 3 ≤ l),area_width (le_max_left _ _),eq]
    · unfold longStart
      rw [eq]

#print axioms shape_coordinates
#print axioms width_at_area

end OppermannP2.JointPivotHarmonicNumeric988
