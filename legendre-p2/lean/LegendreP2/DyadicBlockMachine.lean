module

public import LegendreP2.BlockSieve
public import LegendreP2.Elementary

@[expose] public section

namespace LegendreP2.DyadicBlockMachine
open Finset BlockSieve

abbrev Bounds := Bool → ℕ → ℚ
structure Coeff where
  upper : ℕ → ℚ
  rho : ℚ

structure Coeff.Sound (c : Coeff) (B : Finset ℕ) : Prop where
  major : ∀ j, BlockSieve.coeff B j ≤ (c.upper j:ℝ)
  ratio : (V B)⁻¹ ≤ (c.rho:ℝ)

def mixed (t : Bounds) (s v j i : ℕ) := if Even (j+i) then t true (s+i*v) else t false (s+i*v)

def compensation (h s v j : ℕ) : ℚ :=
  let K := max 1 (multiplicityCap h s v)
  if j<K then (j+1:ℕ)/ (K:ℚ) else 0

def cost (t : Bounds) (c : Coeff) (h s v j : ℕ) : ℚ :=
  let f := mixed t s v j
  let b := compensation h s v j
  c.rho*((∑ i∈range (j+1),c.upper i*f i) + c.upper (j+1)*min 1 (1-b+b*f (j+1)))

def TrueBounds (n : ℕ) (P : Finset ℕ) (t : Bounds) :=
  State n P (fun i => (t false i:ℝ)) (fun i => (t true i:ℝ))

private theorem compensation_range (h s v j : ℕ) : 0≤compensation h s v j ∧
    compensation h s v j≤1 ∧ compensation h s v j ≤ ((j+1:ℕ):ℚ)/(max 1 (multiplicityCap h s v):ℕ) := by
  unfold compensation
  let K := max 1 (multiplicityCap h s v)
  have hK : 0<K := by dsimp [K]; omega
  have pK : 0<(K:ℚ) := Nat.cast_pos.mpr hK
  let R := ((j+1:ℕ):ℚ)/K
  change 0≤(if j<K then R else 0) ∧ (if j<K then R else 0)≤1 ∧ (if j<K then R else 0)≤R
  have rn : 0≤R := by dsimp [R]; positivity
  by_cases less : j<K
  · rw [if_pos less]
    have low : ((j+1:ℕ):ℚ) ≤ K := Nat.cast_le.mpr less
    exact ⟨rn,(div_le_one pK).mpr low,le_rfl⟩
  · rw [if_neg less]; exact ⟨le_rfl,zero_le_one,rn⟩

/-- A single rational candidate price bounds its chosen sign for every true
cofactor d at score s, including repeated factors of the marked integer. -/
theorem cost_sound {n h d s v : ℕ} (j : ℕ) {P B : Finset ℕ} (hd : 0<d) (hs : Scored d s)
    (hv : 15≤v) (hx : n^2+2*n≤2^(h+1)) (dis : Disjoint P B)
    (pr : ∀p∈P,p.Prime) (br : ∀p∈B,p.Prime)
    (sc : ∀p∈B,2^(v-1)≤p^4 ∧ p^4≤2^v)
    {t : Bounds} (old : TrueBounds n P t) (pos : ∀b i, 0≤t b i)
    {c : Coeff} (good : c.Sound B) :
    (-1:ℝ)^j*(T n d (P∪B)/V (P∪B)-1) ≤ (cost t c h s v j:ℝ) := by
  obtain ⟨c0,c1,ck⟩ := compensation_range h s v j
  have pck : (compensation h s v j:ℝ) ≤ ((j+1:ℕ):ℝ)/(max 1 (multiplicityCap h s v):ℕ) := by simpa using (Rat.cast_le (K:=ℝ) |>.mpr ck)
  have p1 : (compensation h s v j:ℝ)≤1 := by exact_mod_cast c1
  have z := scored_block_update (A:=fun i => (c.upper i:ℝ)) j hd hs hv hx dis pr br sc old
    (fun i=>Rat.cast_nonneg.mpr (pos false i)) (fun i=>Rat.cast_nonneg.mpr (pos true i))
    (fun i _ => good.major i) good.ratio (Rat.cast_nonneg.mpr c0) p1 pck
  let f := fun i=>if Even (j+i) then (t true (s+i*v):ℝ) else (t false (s+i*v):ℝ)
  change _ ≤ (c.rho:ℝ)*((∑i∈range (j+1), (c.upper i:ℝ)*f i)+ (c.upper (j+1):ℝ)*min 1
    (1-(compensation h s v j:ℝ)+(compensation h s v j:ℝ)*f (j+1))) at z
  have eqf (i : ℕ) : (mixed t s v j i:ℝ)=f i := by dsimp [mixed,f]; split_ifs <;> rfl
  simpa [cost,Rat.cast_sum,eqf] using z

end LegendreP2.DyadicBlockMachine
