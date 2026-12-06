import OppermannP2.Analytic.ScoreSieveWordMasksSeams
import OppermannP2.Analytic.ScoreTieJointTransport

/-! Bilinear transport for the decoded Euler-score comparisons. -/

namespace OppermannP2.ScoreSieveWordMasks

open Finset LegendreP2.Comparison
open scoped Classical BigOperators

noncomputable section

set_option maxHeartbeats 600000

def comparisonCost (y : ℝ) : ℝ := 1.02+0.32*Real.log y

structure Padding (D : ℕ) (y : ℝ) : Prop where
  large : 1000000 ≤ y
  size_eq : D=⌈y⌉₊

theorem Padding.nonneg {D : ℕ} {y : ℝ} (pad : Padding D y) : 0 ≤ comparisonCost y := by
  have h := Real.log_nonneg (show 1≤y by linarith only [pad.large])
  unfold comparisonCost
  linarith only [h]

private theorem bit_eq_ite (p : Prop) [Decidable p] : (bit p:ℂ) = if p then 1 else 0 := by
  by_cases h : p <;> simp [bit,h]

private theorem transport_lt {α β : Type*} {A : Finset α} {B : Finset β}
    {K : α → β → ℂ} {S y : ℝ} {D : ℕ} [NeZero D]
    (h : Bounded A B K S) (nonneg : 0≤S) (pad : Padding D y)
    (l : α → ℕ) (r : β → ℕ) (hl : ∀ i, l i<D) (hr : ∀ j, r j<D) :
    Bounded A B (fun i j => bit (l i<r j)*K i j) (comparisonCost y*S) := by
  simpa only [bit_eq_ite,comparisonCost] using ScoreTie.transport_less A B h nonneg pad.large pad.size_eq l r hl hr

private theorem transport_gt {α β : Type*} {A : Finset α} {B : Finset β}
    {K : α → β → ℂ} {S y : ℝ} {D : ℕ} [NeZero D]
    (h : Bounded A B K S) (nonneg : 0≤S) (pad : Padding D y)
    (l : α → ℕ) (r : β → ℕ) (hl : ∀ i, l i<D) (hr : ∀ j, r j<D) :
    Bounded A B (fun i j => bit (r j<l i)*K i j) (comparisonCost y*S) := by
  have gh := transport_lt h nonneg pad (fun i => D-1-l i) (fun j => D-1-r j)
    (fun i => by have := hl i; omega) (fun j => by have := hr j; omega)
  have eq (i : α) (j : β) : D-1-l i<D-1-r j ↔ r j<l i := by
    have := hl i
    have := hr j
    omega
  simpa only [eq] using gh

theorem transport_local {α β : Type*} {A : Finset α} {B : Finset β}
    {K : α → β → ℂ} {S : ℝ} (h : Bounded A B K S) (L : α → ℂ) (R : β → ℂ)
    (hl : ∀ i, ‖L i‖≤1) (hr : ∀ j, ‖R j‖≤1) :
    Bounded A B (fun i j => L i*R j*K i j) S := by
  let atom := Formula.atom L R hl hr
  simpa only [atom,Formula.value,Formula.cost,one_mul] using atom.transport A B h

private theorem bit_norm (p : Prop) : ‖(bit p:ℂ)‖≤1 := by
  unfold bit
  split_ifs <;> simp

private theorem bounded_add {α β : Type*} {A : Finset α} {B : Finset β}
    {F G : α → β → ℂ} {S T : ℝ} (f : Bounded A B F S) (g : Bounded A B G T) :
    Bounded A B (fun i j => F i j+G i j) (S+T) := by
  intro a b ha hb
  simp only [mul_add,sum_add_distrib]
  exact (norm_add_le ..).trans (add_le_add (f a b ha hb) (g a b ha hb))

private theorem bounded_sub {α β : Type*} {A : Finset α} {B : Finset β}
    {F G : α → β → ℂ} {S T : ℝ} (f : Bounded A B F S) (g : Bounded A B G T) :
    Bounded A B (fun i j => F i j-G i j) (S+T) := by
  intro a b ha hb
  simp only [mul_sub,sum_sub_distrib]
  exact (norm_sub_le ..).trans (add_le_add (f a b ha hb) (g a b ha hb))

private theorem bounded_ext {α β : Type*} {A : Finset α} {B : Finset β}
    {F G : α → β → ℂ} {S : ℝ} (h : Bounded A B F S) (eq : ∀ i j, F i j=G i j) : Bounded A B G S := by
  have same : F=G := funext fun i => funext fun j => eq i j
  exact same ▸ h

def tieWeight (k n : ℕ) : ℂ := ((Nat.choose ((k+1)+(n+1)) (k+1):ℝ)⁻¹:ℝ)

private theorem transport_weighted_eq {α β : Type*} {A : Finset α} {B : Finset β}
    {K : α → β → ℂ} {S : ℝ} {D : ℕ} [NeZero D]
    (hK : Bounded A B K S) (l : α → ℕ) (r : β → ℕ)
    (hl : ∀ i, l i<D) (hr : ∀ j, r j<D) (k : α → ℕ) (n : β → ℕ) :
    Bounded A B (fun i j => (bit (l i=r j)*tieWeight (k i) (n j))*K i j) S := by
  let F (t : ℝ) (i : α) (j : β) :=
    (ScoreTie.rowFactor (k i) t:ℂ)*(ScoreTie.colFactor (n j) t:ℂ)*K i j
  have total := ScoreTie.transport_unit_integral A B (F:=F) (S:=S)
    (fun i j => (Complex.continuous_ofReal.comp (ScoreTie.continuous_rowFactor _)).mul
      (Complex.continuous_ofReal.comp (ScoreTie.continuous_colFactor _)) |>.mul continuous_const)
    (fun t ht => transport_local hK (fun i => (ScoreTie.rowFactor (k i) t:ℂ))
      (fun j => (ScoreTie.colFactor (n j) t:ℂ))
      (fun i => by
        have h := ScoreTie.rowFactor_mem_Icc (k i) ht
        simpa only [Complex.norm_real,Real.norm_of_nonneg h.1] using h.2)
      (fun j => by
        have h := ScoreTie.colFactor_mem_Icc (n j) ht
        simpa only [Complex.norm_real,Real.norm_of_nonneg h.1] using h.2))
  have gated := ScoreTie.transport_equal A B total l r hl hr
  apply bounded_ext gated
  intro i j
  have eq : (∫ t in (0:ℝ)..1, F t i j) = tieWeight (k i) (n j)*K i j := by
    simp only [F,←Complex.ofReal_mul,intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal,ScoreTie.integral_rowFactor_mul_colFactor,tieWeight]
  rw [eq,bit_eq_ite]
  ring

def jointTie (l₁ l₂ k₁ k₂ ku n₁ n₂ nu : ℕ) : ℂ :=
  if l₁=l₂ then tieWeight ku nu else tieWeight k₁ n₁*tieWeight k₂ n₂

private theorem transport_joint {α β : Type*} {A : Finset α} {B : Finset β}
    {K : α → β → ℂ} {S : ℝ} {D : ℕ} [NeZero D]
    (hK : Bounded A B K S) (l₁ l₂ : α → ℕ) (r₁ r₂ : β → ℕ)
    (hl₁ : ∀ i, l₁ i<D) (hl₂ : ∀ i, l₂ i<D) (hr₁ : ∀ j, r₁ j<D) (hr₂ : ∀ j, r₂ j<D)
    (k₁ k₂ ku : α → ℕ) (n₁ n₂ nu : β → ℕ) :
    Bounded A B (fun i j => (bit (l₁ i=r₁ j)*bit (l₂ i=r₂ j)*
      jointTie (l₁ i) (l₂ i) (k₁ i) (k₂ i) (ku i) (n₁ j) (n₂ j) (nu j))*K i j) S := by
  have original := ScoreTie.transport_joint_equalities A B hK l₁ l₂ r₁ r₂ hl₁ hl₂ hr₁ hr₂ k₁ k₂ ku n₁ n₂ nu
  apply bounded_ext original
  intro i j
  by_cases h₁ : l₁ i=r₁ j
  · by_cases h₂ : l₂ i=r₂ j
    · by_cases same : r₁ j=r₂ j <;> simp [bit,jointTie,tieWeight,h₁,h₂,same]
    · simp [bit,h₁,h₂]
  · simp [bit,h₁]

private theorem guard_row {α β : Type*} {A : Finset α} {B : Finset β}
    {K : α → β → ℂ} {S : ℝ} (hK : Bounded A B K S) (ok : α → Prop) :
    Bounded A B (fun i j => bit (ok i)*K i j) S := by
  simpa only [mul_one] using transport_local hK (fun i => bit (ok i)) (fun _ => 1)
    (fun _ => bit_norm _) (by simp)

/-- A row-local eligibility test affects only the tied part of a seam. -/
theorem transport_seam_eligible {α β : Type*} {A : Finset α} {B : Finset β}
    {K : α → β → ℂ} {S y : ℝ} {D : ℕ} [NeZero D]
    (hK : Bounded A B K S) (hS : 0≤S) (pad : Padding D y)
    (l : α → ℕ) (r : β → ℕ) (hl : ∀ i, l i<D) (hr : ∀ j, r j<D)
    (k : α → ℕ) (n : β → ℕ) (eligible : α → Prop) :
    Bounded A B (fun i j => seamWeight (r j) (l i) (bit (eligible i)*tieWeight (k i) (n j))*K i j)
      ((comparisonCost y+1)*S) := by
  have strict := transport_gt hK hS pad l r hl hr
  have tied := guard_row (transport_weighted_eq hK l r hl hr k n) eligible
  have cost : comparisonCost y*S+S=(comparisonCost y+1)*S := by ring
  rw [←cost]
  apply bounded_ext (bounded_add strict tied)
  intro i j
  have swap : (r j=l i) = (l i=r j) := propext eq_comm
  simp only [seamWeight,swap]
  ring

/-- Each tied seam is guarded locally. The correction uses the same
guarded second seam, and strict seams acquire no eligibility test. -/
theorem transport_mixed_order_eligible {α β : Type*} {A : Finset α} {B : Finset β}
    {K : α → β → ℂ} {S y : ℝ} {D : ℕ} [NeZero D]
    (hK : Bounded A B K S) (hS : 0≤S) (pad : Padding D y)
    (l₁ l₂ lower : α → ℕ) (r₁ r₂ firstScore : β → ℕ)
    (hl₁ : ∀ i, l₁ i<D) (hl₂ : ∀ i, l₂ i<D) (hlow : ∀ i, lower i<D)
    (hr₁ : ∀ j, r₁ j<D) (hr₂ : ∀ j, r₂ j<D) (hscore : ∀ j, firstScore j<D)
    (k₁ k₂ ku : α → ℕ) (n₁ n₂ nu : β → ℕ) (eligible₁ eligible₂ : α → Prop) :
    Bounded A B (fun i j => mixedOrderWeight (r₁ j) (l₁ i) (l₂ i) (r₂ j) (lower i) (firstScore j)
      (bit (eligible₁ i)*tieWeight (k₁ i) (n₁ j)) (bit (eligible₂ i)*tieWeight (k₂ i) (n₂ j))
      (bit (eligible₁ i)*bit (eligible₂ i)*
        jointTie (l₁ i) (l₂ i) (k₁ i) (k₂ i) (ku i) (n₁ j) (n₂ j) (nu j))*K i j)
      ((2*comparisonCost y+1)*(comparisonCost y+1)*S) := by
  have jS := mul_nonneg pad.nonneg hS
  have strict₂ := transport_lt hK hS pad l₂ r₂ hl₂ hr₂
  have tie₂ := guard_row (transport_weighted_eq hK l₂ r₂ hl₂ hr₂ k₂ n₂) eligible₂
  have bothStrict := transport_gt strict₂ jS pad l₁ r₁ hl₁ hr₁
  have firstTie := guard_row (transport_weighted_eq strict₂ l₁ r₁ hl₁ hr₁ k₁ n₁) eligible₁
  have secondTie := transport_gt tie₂ hS pad l₁ r₁ hl₁ hr₁
  have bothTie := guard_row (guard_row
    (transport_joint hK l₁ l₂ r₁ r₂ hl₁ hl₂ hr₁ hr₂ k₁ k₂ ku n₁ n₂ nu) eligible₂) eligible₁
  have badStrict := transport_gt strict₂ jS pad lower firstScore hlow hscore
  have badTie := transport_gt tie₂ hS pad lower firstScore hlow hscore
  have total := bounded_sub (bounded_add (bounded_add (bounded_add bothStrict firstTie) secondTie) bothTie)
    (bounded_add badStrict badTie)
  have cost : (comparisonCost y*(comparisonCost y*S)+comparisonCost y*S+comparisonCost y*S+S)+
      (comparisonCost y*(comparisonCost y*S)+comparisonCost y*S) =
      (2*comparisonCost y+1)*(comparisonCost y+1)*S := by ring
  rw [←cost]
  apply bounded_ext total
  intro i j
  have swap : (r₁ j=l₁ i) = (l₁ i=r₁ j) := propext eq_comm
  simp only [mixedOrderWeight,seamWeight,swap]
  ring

theorem transport_seam {α β : Type*} {A : Finset α} {B : Finset β}
    {K : α → β → ℂ} {S y : ℝ} {D : ℕ} [NeZero D]
    (hK : Bounded A B K S) (nonneg : 0≤S) (pad : Padding D y)
    (l : α → ℕ) (r : β → ℕ) (hl : ∀ i, l i<D) (hr : ∀ j, r j<D) (k : α → ℕ) (n : β → ℕ) :
    Bounded A B (fun i j => seamWeight (r j) (l i) (tieWeight (k i) (n j))*K i j)
      ((comparisonCost y+1)*S) := by
  simpa [bit] using transport_seam_eligible hK nonneg pad l r hl hr k n (fun _ => True)

/-- The mixed order masks use the joint tie weight exactly once and the
lower-score subtraction reuses the same second-seam coefficient. -/
theorem transport_mixed_order {α β : Type*} {A : Finset α} {B : Finset β}
    {K : α → β → ℂ} {S y : ℝ} {D : ℕ} [NeZero D]
    (hK : Bounded A B K S) (hS : 0≤S) (pad : Padding D y)
    (l₁ l₂ lower : α → ℕ) (r₁ r₂ firstScore : β → ℕ)
    (hl₁ : ∀ i, l₁ i<D) (hl₂ : ∀ i, l₂ i<D) (hlow : ∀ i, lower i<D)
    (hr₁ : ∀ j, r₁ j<D) (hr₂ : ∀ j, r₂ j<D) (hscore : ∀ j, firstScore j<D)
    (k₁ k₂ ku : α → ℕ) (n₁ n₂ nu : β → ℕ) :
    Bounded A B (fun i j => mixedOrderWeight (r₁ j) (l₁ i) (l₂ i) (r₂ j) (lower i) (firstScore j)
      (tieWeight (k₁ i) (n₁ j)) (tieWeight (k₂ i) (n₂ j))
      (jointTie (l₁ i) (l₂ i) (k₁ i) (k₂ i) (ku i) (n₁ j) (n₂ j) (nu j))*K i j)
      ((2*comparisonCost y+1)*(comparisonCost y+1)*S) := by
  simpa [bit] using transport_mixed_order_eligible hK hS pad l₁ l₂ lower r₁ r₂ firstScore
    hl₁ hl₂ hlow hr₁ hr₂ hscore k₁ k₂ ku n₁ n₂ nu (fun _ => True) (fun _ => True)

def twoSeamWeight (q u v w : ℕ) (firstTie secondTie bothTie : ℂ) : ℂ :=
  mixedOrderWeight q u v w 0 0 firstTie secondTie bothTie

theorem twoSeamWeight_eq (q u v w : ℕ) (firstTie secondTie bothTie : ℂ) :
    twoSeamWeight q u v w firstTie secondTie bothTie = if q≤u ∧ v≤w then
      (if q=u then if v=w then bothTie else firstTie else if v=w then secondTie else 1) else 0 := by
  simpa [twoSeamWeight] using (mixedOrderWeight_eq (q := q) (u := u) (v := v) (w := w)
    (threshold := 0) (qScore := 0) (uScore := 0) (by omega) (by omega) firstTie secondTie bothTie)

/-- The tied two-seam factor and the three level masks recover the exact
accepted indicator for the locally admissible mixed route. -/
theorem twoSeam_mask_exact {terminal charge : ℕ → ℤ} {J level : ℕ} (fits : level ≤ J)
    {key : ℕ → ℕ} {b bC bH : Bool} {s c h : List ℕ}
    (ns : s≠[]) (nc : c≠[]) (nh : h≠[])
    (os : s.Pairwise fun p q => key q ≤ key p) (oc : c.Pairwise fun p q => key q ≤ key p)
    (oh : h.Pairwise fun p q => key q ≤ key p)
    (afterPrefix : LegendreP2.NestedGeometry.«after» b s = bC)
    (afterMiddle : LegendreP2.NestedGeometry.«after» bC c = bH)
    (scores : ∀ p ∈ s++c++h, 0 ≤ charge p ∧ 0 ≤ terminal p) (firstTie secondTie bothTie : ℂ) :
    twoSeamWeight (top key c) (bot key s) (top key h) (bot key c) firstTie secondTie bothTie *
      levelMask terminal charge J level b bC bH s c h =
      if (s++c++h).Pairwise (fun p q => key q ≤ key p) ∧
          LegendreP2.NestedWeights.accepted (fun l p => l-charge p) (fun l p => terminal p<l) (level:ℤ) b (s++c++h)
      then (if top key c=bot key s then if top key h=bot key c then bothTie else firstTie
        else if top key h=bot key c then secondTie else 1) else 0 := by
  rw [twoSeamWeight_eq,levelMask_exact fits afterPrefix afterMiddle scores]
  simp only [mixed_order ns nc nh os oc oh]
  unfold bit
  split_ifs <;> simp_all

/-- The local large-score conditions remove the lower-score comparison.
Only the four strict/tied configurations remain, with the joint tie at cost one. -/
theorem transport_two_seams {α β : Type*} {A : Finset α} {B : Finset β}
    {K : α → β → ℂ} {S y : ℝ} {D : ℕ} [NeZero D]
    (hK : Bounded A B K S) (hS : 0≤S) (pad : Padding D y)
    (l₁ l₂ : α → ℕ) (r₁ r₂ : β → ℕ)
    (hl₁ : ∀ i, l₁ i<D) (hl₂ : ∀ i, l₂ i<D) (hr₁ : ∀ j, r₁ j<D) (hr₂ : ∀ j, r₂ j<D)
    (k₁ k₂ ku : α → ℕ) (n₁ n₂ nu : β → ℕ) (eligible₁ eligible₂ : α → Prop) :
    Bounded A B (fun i j => twoSeamWeight (r₁ j) (l₁ i) (l₂ i) (r₂ j)
      (bit (eligible₁ i)*tieWeight (k₁ i) (n₁ j)) (bit (eligible₂ i)*tieWeight (k₂ i) (n₂ j))
      (bit (eligible₁ i)*bit (eligible₂ i)*
        jointTie (l₁ i) (l₂ i) (k₁ i) (k₂ i) (ku i) (n₁ j) (n₂ j) (nu j))*K i j)
      ((comparisonCost y+1)^2*S) := by
  have strict₂ := transport_lt hK hS pad l₂ r₂ hl₂ hr₂
  have tie₂ := guard_row (transport_weighted_eq hK l₂ r₂ hl₂ hr₂ k₂ n₂) eligible₂
  have bothStrict := transport_gt strict₂ (mul_nonneg pad.nonneg hS) pad l₁ r₁ hl₁ hr₁
  have firstTie := guard_row (transport_weighted_eq strict₂ l₁ r₁ hl₁ hr₁ k₁ n₁) eligible₁
  have secondTie := transport_gt tie₂ hS pad l₁ r₁ hl₁ hr₁
  have bothTie := guard_row (guard_row
    (transport_joint hK l₁ l₂ r₁ r₂ hl₁ hl₂ hr₁ hr₂ k₁ k₂ ku n₁ n₂ nu) eligible₂) eligible₁
  have cost : comparisonCost y*(comparisonCost y*S)+comparisonCost y*S+comparisonCost y*S+S =
      (comparisonCost y+1)^2*S := by ring
  rw [←cost]
  apply bounded_ext (bounded_add (bounded_add (bounded_add bothStrict firstTie) secondTie) bothTie)
  intro i j
  have swap : (r₁ j=l₁ i) = (l₁ i=r₁ j) := propext eq_comm
  have z : (bit ((0:ℕ)<0):ℂ)=0 := by simp [bit]
  simp only [twoSeamWeight,mixedOrderWeight,z,zero_mul,sub_zero,swap]
  ring

def prefixMask {α β : Type*} (terminal charge : ℕ → ℤ) (J : ℕ) (b : Bool)
    (s : α → List ℕ) (level : β → ℕ) (i : α) (j : β) : ℂ :=
  bit (prefixLeft terminal charge J b (s i) < levelRight J (level j))

def middleMask {α β : Type*} (terminal charge : ℕ → ℤ) (J : ℕ) (bC : Bool)
    (s : α → List ℕ) (c : β → List ℕ) (level : β → ℕ) (i : α) (j : β) : ℂ :=
  bit (middleLeft charge J (s i) < middleRight terminal charge J (level j) bC (c j))

def suffixMask {α β : Type*} (terminal charge : ℕ → ℤ) (J : ℕ) (bH : Bool)
    (s h : α → List ℕ) (c : β → List ℕ) (level : β → ℕ) (i : α) (j : β) : ℂ :=
  bit (suffixLeft terminal charge J bH (s i) (h i) < suffixRight charge J (level j) (c j))

private theorem transport_prefix {α β : Type*} {A : Finset α} {B : Finset β}
    {K : α → β → ℂ} {S y : ℝ} {D J : ℕ} [NeZero D]
    (hK : Bounded A B K S) (hS : 0≤S) (pad : Padding D y) (size : J+2<D)
    (terminal charge : ℕ → ℤ) (b : Bool) (s : α → List ℕ) (level : β → ℕ) :
    Bounded A B (fun i j => prefixMask terminal charge J b s level i j*K i j) (comparisonCost y*S) :=
  transport_lt hK hS pad (fun i => prefixLeft terminal charge J b (s i)) (fun j => levelRight J (level j))
    (fun i => (levelLeft_bounds terminal charge J b (s i) []).1.trans_lt (by omega))
    (fun j => (levelRight_bounds terminal charge J (level j) b []).1.trans_lt size)

private theorem transport_middle {α β : Type*} {A : Finset α} {B : Finset β}
    {K : α → β → ℂ} {S y : ℝ} {D J : ℕ} [NeZero D]
    (hK : Bounded A B K S) (hS : 0≤S) (pad : Padding D y) (size : J+2<D)
    (terminal charge : ℕ → ℤ) (bC : Bool) (s : α → List ℕ) (c : β → List ℕ) (level : β → ℕ) :
    Bounded A B (fun i j => middleMask terminal charge J bC s c level i j*K i j) (comparisonCost y*S) :=
  transport_lt hK hS pad (fun i => middleLeft charge J (s i))
    (fun j => middleRight terminal charge J (level j) bC (c j))
    (fun i => (levelLeft_bounds terminal charge J bC (s i) []).2.1.trans_lt (by omega))
    (fun j => (levelRight_bounds terminal charge J (level j) bC (c j)).2.1.trans_lt size)

private theorem transport_suffix {α β : Type*} {A : Finset α} {B : Finset β}
    {K : α → β → ℂ} {S y : ℝ} {D J : ℕ} [NeZero D]
    (hK : Bounded A B K S) (hS : 0≤S) (pad : Padding D y) (size : J+2<D)
    (terminal charge : ℕ → ℤ) (bH : Bool) (s h : α → List ℕ) (c : β → List ℕ) (level : β → ℕ) :
    Bounded A B (fun i j => suffixMask terminal charge J bH s h c level i j*K i j) (comparisonCost y*S) :=
  transport_lt hK hS pad (fun i => suffixLeft terminal charge J bH (s i) (h i))
    (fun j => suffixRight charge J (level j) (c j))
    (fun i => (levelLeft_bounds terminal charge J bH (s i) (h i)).2.2.trans_lt (by omega))
    (fun j => (levelRight_bounds terminal charge J (level j) bH (c j)).2.2.trans_lt size)

/-- The front word needs two comparisons at a marked level. -/
theorem transport_front_levels {α β : Type*} {A : Finset α} {B : Finset β}
    {K : α → β → ℂ} {S y : ℝ} {D J : ℕ} [NeZero D]
    (hK : Bounded A B K S) (hS : 0≤S) (pad : Padding D y) (size : J+2<D)
    (terminal charge : ℕ → ℤ) (b bC : Bool) (s : α → List ℕ) (c : β → List ℕ) (level : β → ℕ) :
    Bounded A B (fun i j =>
      prefixMask terminal charge J b s level i j*middleMask terminal charge J bC s c level i j*K i j)
      (comparisonCost y^2*S) := by
  have inner := transport_middle hK hS pad size terminal charge bC s c level
  have outer := transport_prefix inner (mul_nonneg pad.nonneg hS) pad size terminal charge b s level
  have cost : comparisonCost y*(comparisonCost y*S)=comparisonCost y^2*S := by ring
  simpa only [cost, mul_assoc] using outer

/-- Fixing the base level makes the prefix comparison a row coefficient. -/
theorem transport_front_base_levels {α β : Type*} {A : Finset α} {B : Finset β}
    {K : α → β → ℂ} {S y : ℝ} {D J : ℕ} [NeZero D]
    (hK : Bounded A B K S) (hS : 0≤S) (pad : Padding D y) (size : J+2<D)
    (terminal charge : ℕ → ℤ) (b bC : Bool) (s : α → List ℕ) (c : β → List ℕ) (level : ℕ) :
    Bounded A B (fun i j =>
      prefixMask terminal charge J b s (fun _ => level) i j*
        middleMask terminal charge J bC s c (fun _ => level) i j*K i j) (comparisonCost y*S) := by
  have inner := transport_middle hK hS pad size terminal charge bC s c (fun _ => level)
  have outer := transport_local inner
    (fun i => bit (prefixLeft terminal charge J b (s i)<levelRight J level)) (fun _ => 1)
    (fun _ => bit_norm _) (by simp)
  simpa only [prefixMask,mul_one,mul_assoc] using outer

theorem transport_mixed_levels {α β : Type*} {A : Finset α} {B : Finset β}
    {K : α → β → ℂ} {S y : ℝ} {D J : ℕ} [NeZero D]
    (hK : Bounded A B K S) (hS : 0≤S) (pad : Padding D y) (size : J+2<D)
    (terminal charge : ℕ → ℤ) (b bC bH : Bool) (s h : α → List ℕ) (c : β → List ℕ) (level : β → ℕ) :
    Bounded A B (fun i j => levelMask terminal charge J (level j) b bC bH (s i) (c j) (h i)*K i j)
      (comparisonCost y^3*S) := by
  have inner := transport_suffix hK hS pad size terminal charge bH s h c level
  have outer := transport_front_levels inner (mul_nonneg pad.nonneg hS) pad size terminal charge b bC s c level
  have cost : comparisonCost y^2*(comparisonCost y*S)=comparisonCost y^3*S := by ring
  simpa only [levelMask,prefixMask,middleMask,suffixMask,cost,mul_assoc] using outer

theorem transport_mixed_base_levels {α β : Type*} {A : Finset α} {B : Finset β}
    {K : α → β → ℂ} {S y : ℝ} {D J : ℕ} [NeZero D]
    (hK : Bounded A B K S) (hS : 0≤S) (pad : Padding D y) (size : J+2<D)
    (terminal charge : ℕ → ℤ) (b bC bH : Bool) (s h : α → List ℕ) (c : β → List ℕ) (level : ℕ) :
    Bounded A B (fun i j => levelMask terminal charge J level b bC bH (s i) (c j) (h i)*K i j)
      (comparisonCost y^2*S) := by
  have inner := transport_suffix hK hS pad size terminal charge bH s h c (fun _ => level)
  have outer := transport_front_base_levels inner (mul_nonneg pad.nonneg hS) pad size terminal charge b bC s c level
  have cost : comparisonCost y*(comparisonCost y*S)=comparisonCost y^2*S := by ring
  simpa only [levelMask,prefixMask,middleMask,suffixMask,cost,mul_assoc] using outer

inductive AxisLevel (β : Type*) where
  | base (value : ℕ)
  | marked (value : β → ℕ)

def AxisLevel.at {β : Type*} : AxisLevel β → β → ℕ
  | .base l => fun _ => l
  | .marked l => l

def AxisLevel.price {β : Type*} (L : AxisLevel β) (j : ℝ) : ℝ :=
  match L with
  | .base _ => 1
  | .marked _ => j

/-- The already resolved front order and the level tests apply to the
same rectangle, with no extra factor for changing the order of gates. -/
theorem transport_front_packet_eligible {α β : Type*} {A : Finset α} {B : Finset β}
    {K : α → β → ℂ} {S y : ℝ} {D J : ℕ} [NeZero D]
    (hK : Bounded A B K S) (hS : 0≤S) (pad : Padding D y) (size : J+2<D)
    (terminal charge : ℕ → ℤ) (b bC : Bool) (s : α → List ℕ) (c : β → List ℕ)
    (level : AxisLevel β) (l : α → ℕ) (r : β → ℕ)
    (hl : ∀ i, l i<D) (hr : ∀ j, r j<D) (k : α → ℕ) (n : β → ℕ) (eligible : α → Prop) :
    Bounded A B (fun i j => seamWeight (r j) (l i) (bit (eligible i)*tieWeight (k i) (n j)) *
      (prefixMask terminal charge J b s level.at i j * middleMask terminal charge J bC s c level.at i j) * K i j)
      ((comparisonCost y+1)*comparisonCost y*level.price (comparisonCost y)*S) := by
  have ordered := transport_seam_eligible hK hS pad l r hl hr k n eligible
  have ononneg := mul_nonneg (add_nonneg pad.nonneg zero_le_one) hS
  cases level with
  | base v =>
    have result := transport_front_base_levels ordered ononneg pad size terminal charge b bC s c v
    have cost : comparisonCost y*((comparisonCost y+1)*S) =
        (comparisonCost y+1)*comparisonCost y*1*S := by ring
    rw [AxisLevel.price,←cost]
    apply bounded_ext result
    intro i j
    simp only [AxisLevel.at]
    ring
  | marked v =>
    have result := transport_front_levels ordered ononneg pad size terminal charge b bC s c v
    have cost : comparisonCost y^2*((comparisonCost y+1)*S) =
        (comparisonCost y+1)*comparisonCost y*comparisonCost y*S := by ring
    rw [AxisLevel.price,←cost]
    apply bounded_ext result
    intro i j
    simp only [AxisLevel.at]
    ring

theorem transport_mixed_packet_eligible {α β : Type*} {A : Finset α} {B : Finset β}
    {K : α → β → ℂ} {S y : ℝ} {D J : ℕ} [NeZero D]
    (hK : Bounded A B K S) (hS : 0≤S) (pad : Padding D y) (size : J+2<D)
    (terminal charge : ℕ → ℤ) (b bC bH : Bool) (s h : α → List ℕ) (c : β → List ℕ)
    (level : AxisLevel β) (l₁ l₂ lower : α → ℕ) (r₁ r₂ firstScore : β → ℕ)
    (hl₁ : ∀ i, l₁ i<D) (hl₂ : ∀ i, l₂ i<D) (hlow : ∀ i, lower i<D)
    (hr₁ : ∀ j, r₁ j<D) (hr₂ : ∀ j, r₂ j<D) (hscore : ∀ j, firstScore j<D)
    (k₁ k₂ ku : α → ℕ) (n₁ n₂ nu : β → ℕ) (eligible₁ eligible₂ : α → Prop) :
    Bounded A B (fun i j => mixedOrderWeight (r₁ j) (l₁ i) (l₂ i) (r₂ j) (lower i) (firstScore j)
      (bit (eligible₁ i)*tieWeight (k₁ i) (n₁ j)) (bit (eligible₂ i)*tieWeight (k₂ i) (n₂ j))
      (bit (eligible₁ i)*bit (eligible₂ i)*jointTie (l₁ i) (l₂ i) (k₁ i) (k₂ i) (ku i) (n₁ j) (n₂ j) (nu j)) *
      levelMask terminal charge J (level.at j) b bC bH (s i) (c j) (h i) * K i j)
      ((2*comparisonCost y+1)*(comparisonCost y+1)*comparisonCost y^2*level.price (comparisonCost y)*S) := by
  have ordered := transport_mixed_order_eligible hK hS pad l₁ l₂ lower r₁ r₂ firstScore
    hl₁ hl₂ hlow hr₁ hr₂ hscore k₁ k₂ ku n₁ n₂ nu eligible₁ eligible₂
  have ononneg : 0≤(2*comparisonCost y+1)*(comparisonCost y+1)*S := by
    have nonneg := pad.nonneg
    positivity
  cases level with
  | base v =>
    have result := transport_mixed_base_levels ordered ononneg pad size terminal charge b bC bH s h c v
    have cost : comparisonCost y^2*((2*comparisonCost y+1)*(comparisonCost y+1)*S) =
        (2*comparisonCost y+1)*(comparisonCost y+1)*comparisonCost y^2*1*S := by ring
    rw [AxisLevel.price,←cost]
    apply bounded_ext result
    intro i j
    simp only [AxisLevel.at]
    ring
  | marked v =>
    have result := transport_mixed_levels ordered ononneg pad size terminal charge b bC bH s h c v
    have cost : comparisonCost y^3*((2*comparisonCost y+1)*(comparisonCost y+1)*S) =
        (2*comparisonCost y+1)*(comparisonCost y+1)*comparisonCost y^2*comparisonCost y*S := by ring
    rw [AxisLevel.price,←cost]
    apply bounded_ext result
    intro i j
    simp only [AxisLevel.at]
    ring

theorem transport_front_packet {α β : Type*} {A : Finset α} {B : Finset β}
    {K : α → β → ℂ} {S y : ℝ} {D J : ℕ} [NeZero D]
    (hK : Bounded A B K S) (hS : 0≤S) (pad : Padding D y) (size : J+2<D)
    (terminal charge : ℕ → ℤ) (b bC : Bool) (s : α → List ℕ) (c : β → List ℕ)
    (level : AxisLevel β) (l : α → ℕ) (r : β → ℕ)
    (hl : ∀ i, l i<D) (hr : ∀ j, r j<D) (k : α → ℕ) (n : β → ℕ) :
    Bounded A B (fun i j => seamWeight (r j) (l i) (tieWeight (k i) (n j)) *
      (prefixMask terminal charge J b s level.at i j * middleMask terminal charge J bC s c level.at i j) * K i j)
      ((comparisonCost y+1)*comparisonCost y*level.price (comparisonCost y)*S) := by
  simpa [bit] using transport_front_packet_eligible hK hS pad size terminal charge b bC s c level l r hl hr k n
    (fun _ => True)

theorem transport_mixed_packet {α β : Type*} {A : Finset α} {B : Finset β}
    {K : α → β → ℂ} {S y : ℝ} {D J : ℕ} [NeZero D]
    (hK : Bounded A B K S) (hS : 0≤S) (pad : Padding D y) (size : J+2<D)
    (terminal charge : ℕ → ℤ) (b bC bH : Bool) (s h : α → List ℕ) (c : β → List ℕ)
    (level : AxisLevel β) (l₁ l₂ lower : α → ℕ) (r₁ r₂ firstScore : β → ℕ)
    (hl₁ : ∀ i, l₁ i<D) (hl₂ : ∀ i, l₂ i<D) (hlow : ∀ i, lower i<D)
    (hr₁ : ∀ j, r₁ j<D) (hr₂ : ∀ j, r₂ j<D) (hscore : ∀ j, firstScore j<D)
    (k₁ k₂ ku : α → ℕ) (n₁ n₂ nu : β → ℕ) :
    Bounded A B (fun i j => mixedOrderWeight (r₁ j) (l₁ i) (l₂ i) (r₂ j) (lower i) (firstScore j)
      (tieWeight (k₁ i) (n₁ j)) (tieWeight (k₂ i) (n₂ j))
      (jointTie (l₁ i) (l₂ i) (k₁ i) (k₂ i) (ku i) (n₁ j) (n₂ j) (nu j)) *
      levelMask terminal charge J (level.at j) b bC bH (s i) (c j) (h i) * K i j)
      ((2*comparisonCost y+1)*(comparisonCost y+1)*comparisonCost y^2*level.price (comparisonCost y)*S) := by
  simpa [bit] using transport_mixed_packet_eligible hK hS pad size terminal charge b bC bH s h c level
    l₁ l₂ lower r₁ r₂ firstScore hl₁ hl₂ hlow hr₁ hr₂ hscore k₁ k₂ ku n₁ n₂ nu (fun _ => True) (fun _ => True)

theorem transport_two_seam_packet {α β : Type*} {A : Finset α} {B : Finset β}
    {K : α → β → ℂ} {S y : ℝ} {D J : ℕ} [NeZero D]
    (hK : Bounded A B K S) (hS : 0≤S) (pad : Padding D y) (size : J+2<D)
    (terminal charge : ℕ → ℤ) (b bC bH : Bool) (s h : α → List ℕ) (c : β → List ℕ)
    (level : AxisLevel β) (l₁ l₂ : α → ℕ) (r₁ r₂ : β → ℕ)
    (hl₁ : ∀ i, l₁ i<D) (hl₂ : ∀ i, l₂ i<D) (hr₁ : ∀ j, r₁ j<D) (hr₂ : ∀ j, r₂ j<D)
    (k₁ k₂ ku : α → ℕ) (n₁ n₂ nu : β → ℕ) (eligible₁ eligible₂ : α → Prop) :
    Bounded A B (fun i j => twoSeamWeight (r₁ j) (l₁ i) (l₂ i) (r₂ j)
      (bit (eligible₁ i)*tieWeight (k₁ i) (n₁ j)) (bit (eligible₂ i)*tieWeight (k₂ i) (n₂ j))
      (bit (eligible₁ i)*bit (eligible₂ i)*
        jointTie (l₁ i) (l₂ i) (k₁ i) (k₂ i) (ku i) (n₁ j) (n₂ j) (nu j)) *
      levelMask terminal charge J (level.at j) b bC bH (s i) (c j) (h i) * K i j)
      ((comparisonCost y+1)^2*comparisonCost y^2*level.price (comparisonCost y)*S) := by
  have ordered := transport_two_seams hK hS pad l₁ l₂ r₁ r₂ hl₁ hl₂ hr₁ hr₂ k₁ k₂ ku n₁ n₂ nu eligible₁ eligible₂
  have ononneg : 0≤(comparisonCost y+1)^2*S := by positivity
  cases level with
  | base v =>
    have result := transport_mixed_base_levels ordered ononneg pad size terminal charge b bC bH s h c v
    have cost : comparisonCost y^2*((comparisonCost y+1)^2*S) =
        (comparisonCost y+1)^2*comparisonCost y^2*1*S := by ring
    rw [AxisLevel.price,←cost]
    apply bounded_ext result
    intro i j
    simp only [AxisLevel.at]
    ring
  | marked v =>
    have result := transport_mixed_levels ordered ononneg pad size terminal charge b bC bH s h c v
    have cost : comparisonCost y^3*((comparisonCost y+1)^2*S) =
        (comparisonCost y+1)^2*comparisonCost y^2*comparisonCost y*S := by ring
    rw [AxisLevel.price,←cost]
    apply bounded_ext result
    intro i j
    simp only [AxisLevel.at]
    ring

/-- When the ordinary column is empty, the only possible coupled test
is the prefix at the marked level. -/
theorem transport_row_packet {α β : Type*} {A : Finset α} {B : Finset β}
    {K : α → β → ℂ} {S y : ℝ} {D J : ℕ} [NeZero D]
    (hK : Bounded A B K S) (hS : 0≤S) (pad : Padding D y) (size : J+2<D)
    (terminal charge : ℕ → ℤ) (b : Bool) (s : α → List ℕ) (level : AxisLevel β) :
    Bounded A B (fun i j => prefixMask terminal charge J b s level.at i j * K i j)
      (level.price (comparisonCost y)*S) := by
  cases level with
  | base v =>
    have localBound := transport_local hK
      (fun i => bit (prefixLeft terminal charge J b (s i) < levelRight J v))
      (fun _ => (1:ℂ)) (fun _ => bit_norm _) (by simp)
    simpa only [AxisLevel.at,AxisLevel.price,prefixMask,one_mul,mul_one] using localBound
  | marked v =>
    exact transport_prefix hK hS pad size terminal charge b s v

#print axioms transport_front_levels
#print axioms transport_mixed_levels
#print axioms transport_mixed_base_levels
#print axioms transport_mixed_order
#print axioms transport_seam_eligible
#print axioms transport_mixed_order_eligible
#print axioms transport_front_packet
#print axioms transport_front_packet_eligible
#print axioms transport_mixed_packet
#print axioms transport_mixed_packet_eligible
#print axioms transport_two_seam_packet
#print axioms twoSeam_mask_exact
#print axioms transport_row_packet

end
end OppermannP2.ScoreSieveWordMasks
