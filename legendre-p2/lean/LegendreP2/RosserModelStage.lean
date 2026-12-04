module

public import LegendreP2.RosserFixedStage

@[expose] public section

namespace LegendreP2.Rosser.Groups
open Finset BlockSieve
noncomputable section

abbrev NatTable := Bool→ℕ→ℕ

def largest (L seed : ℕ) (a : NatTable) : ℕ :=
  max seed ((range L).sup (fun i=>max (a false i) (a true i)))

theorem largest_cell (L seed : ℕ) (a : NatTable) (b : Bool) {i : ℕ} (h:i<L) :
    a b i≤largest L seed a := by
  have e := Finset.le_sup (f:=fun i=>max (a false i) (a true i)) (mem_range.mpr h)
  cases b
  · exact (le_max_left ..).trans (e.trans (le_max_right ..))
  · exact (le_max_right ..).trans (e.trans (le_max_right ..))

def update (c : Packet) (v L : ℕ) (a : NatTable) (penalty : Bool) (b : Bool) (j : ℕ) : ℕ :=
  let m:=largest L (if penalty then Q else 0) a
  total c (fun i=>a (phase b i) (j-i*v)) penalty (depth v b j) m

def rawError (c : Packet) (v L : ℕ) (a : NatTable) (b : Bool) (j : ℕ) : ℕ :=
  qmul (update c v L a true b j) c.rho

def clear (c : Packet) (v L : ℕ) (a : NatTable) (j : ℕ) : Bool :=
  decide (Q≤rawError c v L a false j)

def nextError (c : Packet) (v L : ℕ) (a : NatTable) (b : Bool) (j : ℕ) : ℕ :=
  if !b && clear c v L a j then Q else rawError c v L a b j

def nextProfile (c : Packet) (v L : ℕ) (err a : NatTable) (b : Bool) (j : ℕ) : ℕ :=
  if !b && (clear c v L err j || decide (j<v)) then 0 else update c v L a false b j

private theorem frac_mono {a b : ℕ} (h:a≤b) : frac a≤frac b := by
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)

private theorem total_update {c : Packet} {B : Finset ℕ} (hc:c.Sound B)
    (v L : ℕ) (a : NatTable) (penalty b : Bool) (j : ℕ) (hj:j<L) (old : ℕ→ℝ)
    (h : ∀i≤depth v b j,old i≤frac (a (phase b i) (j-i*v))) :
    (if penalty then remainder B (depth v b j) else 0)+(∑i∈range (depth v b j+1),coeff B i*old i)≤
      frac (update c v L a penalty b j) := by
  rw [←atom_sum]
  apply total_sound hc old _ penalty _ _ h
  · intro i hi
    exact (h i hi).trans (frac_mono (largest_cell L _ a _ (by omega)))
  · cases penalty with
    | false=>exact frac_nonnegative _
    | true=>
      have hQ:frac Q=1:=div_self (Nat.cast_pos.mpr qpos).ne'
      rw [←hQ];exact frac_mono (le_max_left ..)

/-- The two signs of the unmasked real model use the same rounded transition
and the same reciprocal Euler product. -/
theorem raw_error_bound {c : Packet} {B : Finset ℕ} (hc:c.Sound B)
    {s : ℝ} (hs:s≠0) (f : Table) (a : NatTable) {v L : ℕ} (hv:0<v)
    (hold:∀b j,j<L → error s f b j≤frac (a b j)) (b : Bool) {j : ℕ} (hj:j<L) :
    error (V B*s) (expansion v (-1) B f) b j≤frac (rawError c v L a b j) := by
  rw [error_expansion v hv B hc.prime s hs,through v hv]
  simp only [one_pow,one_mul]
  have h:=total_update hc v L a true b j hj
    (fun i=>error s f (phase b i) (j-i*v)) (fun i _=>hold _ _ (by omega))
  simp only [if_true] at h
  rw [div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (V_pos hc.prime).le)).trans
    ((mul_le_mul_of_nonneg_left hc.product (frac_nonnegative _)).trans (frac_qmul ..))

theorem masked_error_bound {s : ℝ} (hs:s≠0) (f g : Table) (a : NatTable)
    (cut : ℕ→Bool) (b : Bool) (j : ℕ)
    (physical:g b j=mask cut f b j) (raw:error s f b j≤frac (a b j)) :
    error s g b j≤frac (if !b && cut j then Q else a b j) := by
  unfold error at raw ⊢
  rw [physical,mask]
  cases b with
  | true=>simpa using raw
  | false=>
    simp only [Bool.not_false,Bool.true_and]
    split <;>rename_i e
    · simp [dir,hs,frac,(Nat.cast_pos.mpr qpos : 0<(Q:ℝ)).ne']
    · exact raw

/-- Merging one nonempty physical group, with its lower clipping decision. -/
theorem model_step {c : Packet} {p : ℕ} {ps : List ℕ} (hc:c.Sound (p::ps).toFinset)
    (nd:(p::ps).Nodup) (ss : List SieveStep) {s : ℝ} (hs:s≠0)
    (a : NatTable) {v L : ℕ} (hv:0<v)
    (hold:∀b j,j<L → error s (read (model ss)) b j≤frac (a b j))
    (b : Bool) {j : ℕ} (hj:j<L) :
    error (V (p::ps).toFinset*s) (read (model (maskedSteps v (clear c v L a) (p::ps)++ss))) b j≤
      frac (nextError c v L a b j) := by
  exact masked_error_bound (mul_ne_zero (V_pos hc.prime).ne' hs)
    (expansion v (-1) (p::ps).toFinset (read (model ss))) _ (rawError c v L a) (clear c v L a) b j
    (masked_model ss v (clear c v L a) p ps nd b j)
    (raw_error_bound hc hs (read (model ss)) a hv hold b hj)

/-- Legal source levels for a positive profile are propagated through all
admitted layers. The same theorem covers the cost moment and every slack. -/
theorem profile_step {c : Packet} {p : ℕ} {ps : List ℕ} (hc:c.Sound (p::ps).toFinset)
    (nd:(p::ps).Nodup) (ss : List SieveStep) (score : ℕ→ℕ) (f : ℕ→ℝ)
    (E a : NatTable) {v L lower : ℕ} (hv:0<v) (prior:lower≤v) (same:∀q∈p::ps,score q=v)
    (hold:∀b j,j<L → (b=true ∨ lower≤j) → support score f ss b j≤frac (a b j))
    (b : Bool) {j : ℕ} (hj:j<L) (live:b=true ∨ v≤j) :
    support score f (maskedSteps v (clear c v L E) (p::ps)++ss) b j≤frac (nextProfile c v L E a b j) := by
  have sel : (!b && (clear c v L E j || decide (j<v)))=(!b && clear c v L E j) := by
    rcases live with eq|high
    · simp [eq]
    · simp [Nat.not_lt.mpr high]
  rw [masked_support score f ss v p ps _ nd same,mask,nextProfile,sel]
  split
  · exact frac_nonnegative _
  · rw [through v hv]
    simp only [one_pow,one_mul]
    apply le_trans _ (total_update hc v L a false b j hj
      (fun i=>support score f ss (phase b i) (j-i*v)) ?_)
    · simp
    · intro i hi
      exact hold _ _ (by omega) ((source_live hv b live hi).imp_right (fun h=>prior.trans h))

theorem uncut_profile {c : Packet} {B : Finset ℕ} (hc:c.Sound B)
    (f : Table) (a : NatTable) {v L lower : ℕ} (hv:0<v) (prior:lower≤v)
    (hold:∀b j,j<L → (b=true ∨ lower≤j) → f b j≤frac (a b j))
    (b : Bool) {j : ℕ} (hj:j<L) (live:b=true ∨ v≤j) :
    expansion v 1 B f b j≤frac (update c v L a false b j) := by
  rw [through v hv];simp only [one_pow,one_mul]
  apply le_trans _ (total_update hc v L a false b j hj (fun i=>f (phase b i) (j-i*v)) ?_)
  · simp
  · intro i hi;exact hold _ _ (by omega) ((source_live hv b live hi).imp_right (fun h=>prior.trans h))

/-- A chosen cut may come from a larger certified integer majorant. Clearing
any lower cell gives exact relative error one and zero support moment. -/
theorem model_arbitrary {c : Packet} {p : ℕ} {ps : List ℕ} (hc:c.Sound (p::ps).toFinset)
    (nd:(p::ps).Nodup) (ss : List SieveStep) {s : ℝ} (hs:s≠0)
    (a raw : NatTable) (cut : ℕ→Bool) {v L : ℕ} (hv:0<v)
    (hold:∀b j,j<L → error s (read (model ss)) b j≤frac (a b j))
    (b : Bool) {j : ℕ} (hj:j<L) (major:rawError c v L a b j≤raw b j) :
    error (V (p::ps).toFinset*s) (read (model (maskedSteps v cut (p::ps)++ss))) b j≤
      frac (if !b && cut j then Q else raw b j) :=
  masked_error_bound (mul_ne_zero (V_pos hc.prime).ne' hs)
    (expansion v (-1) (p::ps).toFinset (read (model ss))) _ raw cut b j
    (masked_model ss v cut p ps nd b j) ((raw_error_bound hc hs _ a hv hold b hj).trans (frac_mono major))

theorem profile_arbitrary {c : Packet} {p : ℕ} {ps : List ℕ} (hc:c.Sound (p::ps).toFinset)
    (nd:(p::ps).Nodup) (ss : List SieveStep) (score : ℕ→ℕ) (f : ℕ→ℝ)
    (a raw : NatTable) (cut : ℕ→Bool) {v L lower : ℕ} (hv:0<v) (prior:lower≤v)
    (same:∀q∈p::ps,score q=v)
    (hold:∀b j,j<L → (b=true ∨ lower≤j) → support score f ss b j≤frac (a b j))
    (b : Bool) {j : ℕ} (hj:j<L) (live:b=true ∨ v≤j) (major:update c v L a false b j≤raw b j) :
    support score f (maskedSteps v cut (p::ps)++ss) b j≤frac (if !b && cut j then 0 else raw b j) := by
  rw [masked_support score f ss v p ps cut nd same,mask];split
  · exact frac_nonnegative _
  · exact (uncut_profile hc _ a hv prior hold b hj live).trans (frac_mono major)

end
end LegendreP2.Rosser.Groups
