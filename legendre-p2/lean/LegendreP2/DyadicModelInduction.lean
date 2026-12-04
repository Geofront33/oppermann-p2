module

public import LegendreP2.DyadicModelPackets
public import LegendreP2.RosserModelStage

@[expose] public section

namespace LegendreP2.DyadicRosserSchedule
open Finset Rosser Rosser.Groups BlockSieve
noncomputable section

def errorFloorFor (coeffs : ℕ→Packet) (L v : ℕ) (cut : ℕ→ℕ→Bool) (E : NatTable) (b : Bool) (j : ℕ) :=
  if (coeffs v).ell 1=0 then E b j
  else if !b && cut v j then Q else rawError (coeffs v) v L E b j

def profileFloorFor (coeffs : ℕ→Packet) (L v : ℕ) (cut : ℕ→ℕ→Bool) (P : NatTable) (b : Bool) (j : ℕ) :=
  if (coeffs v).ell 1=0 then P b j
  else if !b && cut v j then 0 else update (coeffs v) v L P false b j

abbrev errorFloor := errorFloorFor packet
abbrev profileFloor := profileFloorFor packet

def actualDensity (cut : ℕ→ℕ→Bool) (v : ℕ) :=
  density (fun s=>(s.prime:ℝ)⁻¹) (schedule cut v)

private theorem frac_le {x y : ℕ} (h : x≤y) : frac x≤frac y :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)

/-- A single induction for every upper and lower model level through an
arbitrary certified cutoff. The lower clipping mask may be chosen freely. -/
theorem model_induction_for {Z L : ℕ} (coeffs : ℕ→Packet)
    (sound : ∀v≤Z,(coeffs v).Sound (bucket v))
    (empty : ∀v≤Z,(coeffs v).ell 1=0 ↔ primes v=[])
    (cut : ℕ→ℕ→Bool) (E : ℕ→NatTable)
    (step : ∀v<Z,∀b j,j<L→errorFloorFor coeffs L (v+1) cut (E v) b j ≤ E (v+1) b j) :
    ∀v≤Z,∀b j,j<L→error (actualDensity cut v) (read (model (schedule cut v))) b j≤frac (E v b j) := by
  intro v
  induction v with
  | zero =>
    intro _ b j _
    cases b <;> simpa [actualDensity,schedule,error,Groups.read,model,density,evaluate,trivialBand,dir] using (frac_nonnegative _)
  | succ v ih =>
    intro lim b j bound
    have hv : 0<v+1:=by omega
    have jump:=step v (by omega) b j bound
    have hs : (coeffs (v+1)).Sound (bucket (v+1)):=sound _ lim
    have eq:=empty _ lim
    cases ps : primes (v+1) with
    | nil =>
      have skip:=eq.mpr ps
      rw [errorFloorFor,if_pos skip] at jump
      have sched : schedule cut (v+1)=schedule cut v := by rw [schedule,ps];rfl
      dsimp only [actualDensity];rw [sched]
      exact (ih (by omega) b j bound).trans (frac_le jump)
    | cons p ps' =>
      have no : (coeffs (v+1)).ell 1≠0 := fun e=>by simpa [ps] using eq.mp e
      rw [errorFloorFor,if_neg no] at jump
      have bin : (p::ps').toFinset=bucket (v+1) := ps ▸ block_set (v+1)
      have unique : (p::ps').Nodup := ps ▸ ((primes_descending _).imp (fun h=>ne_of_gt h))
      have h:=model_arbitrary (bin ▸ hs) unique (schedule cut v) (density_pos cut v).ne'
        (E v) (rawError (coeffs (v+1)) (v+1) L (E v)) (cut (v+1)) hv
        (ih (by omega)) b bound le_rfl
      rw [bin] at h
      change error (density _ (schedule cut (v+1))) _ _ _ ≤ _
      rw [next_density,schedule,ps]
      exact h.trans (frac_le jump)

/-- The same schedule and mask give a support-profile induction for any
nonnegative terminal cost with checked initial values. -/
theorem profile_induction_for {Z L : ℕ} (coeffs : ℕ→Packet)
    (sound : ∀v≤Z,(coeffs v).Sound (bucket v))
    (empty : ∀v≤Z,(coeffs v).ell 1=0 ↔ primes v=[])
    (cut : ℕ→ℕ→Bool) (f : ℕ→ℝ) (P : ℕ→NatTable)
    (init : ∀b j,j<L→f j≤frac (P 0 b j))
    (step : ∀v<Z,∀b j,j<L→(b=true ∨ v+1≤j)→profileFloorFor coeffs L (v+1) cut (P v) b j≤P (v+1) b j) :
    ∀v≤Z,∀b j,j<L→(b=true ∨ v≤j)→
      support CompletePrimes.score f (schedule cut v) b j≤frac (P v b j) := by
  intro v
  induction v with
  | zero => intro _ b j l _;simpa only [schedule,support_nil] using init b j l
  | succ v ih =>
    intro lim b j l live
    have hv : 0<v+1 := by omega
    have jump:=step v (by omega) b j l live
    have hs : (coeffs (v+1)).Sound (bucket (v+1)):=sound _ lim
    have eq:=empty _ lim
    cases ps : primes (v+1) with
    | nil =>
      rw [profileFloorFor,if_pos (eq.mpr ps)] at jump
      rw [schedule,ps];change support _ _ (schedule cut v) _ _ ≤ _
      exact (ih (by omega) b j l (live.imp_right (fun _=>by omega))).trans (frac_le jump)
    | cons p ps' =>
      have no : (coeffs (v+1)).ell 1≠0 := fun e=>by simpa [ps] using eq.mp e
      rw [profileFloorFor,if_neg no] at jump
      have bin : (p::ps').toFinset=bucket (v+1) := ps ▸ block_set (v+1)
      have unique : (p::ps').Nodup := ps ▸ ((primes_descending _).imp (fun h=>ne_of_gt h))
      have same (x : ℕ) (mem : x∈p::ps') := ((primes_spec hv).mp (ps ▸ mem)).2
      have h:=profile_arbitrary (bin ▸ hs) unique (schedule cut v) CompletePrimes.score f (P v)
        (update (coeffs (v+1)) (v+1) L (P v) false) (cut (v+1)) hv (Nat.le_succ v)
        same (ih (by omega)) b l live le_rfl
      rw [schedule,ps];exact h.trans (frac_le jump)

theorem model_induction (bt : DusartReduction.ButheTheta2) {Z L : ℕ} (maxZ : Z≤248)
    (cut : ℕ→ℕ→Bool) (E : ℕ→NatTable)
    (step : ∀v<Z,∀b j,j<L→errorFloor L (v+1) cut (E v) b j ≤ E (v+1) b j) :
    ∀v≤Z,∀b j,j<L→error (actualDensity cut v) (read (model (schedule cut v))) b j≤frac (E v b j) :=
  model_induction_for packet (fun _ h=>packet_sound bt (h.trans maxZ))
    (fun _ h=>skip_iff bt (h.trans maxZ)) cut E step

theorem profile_induction (bt : DusartReduction.ButheTheta2) {Z L : ℕ} (maxZ : Z≤248)
    (cut : ℕ→ℕ→Bool) (f : ℕ→ℝ) (P : ℕ→NatTable)
    (init : ∀b j,j<L→f j≤frac (P 0 b j))
    (step : ∀v<Z,∀b j,j<L→(b=true ∨ v+1≤j)→profileFloor L (v+1) cut (P v) b j≤P (v+1) b j) :
    ∀v≤Z,∀b j,j<L→(b=true ∨ v≤j)→support CompletePrimes.score f (schedule cut v) b j≤frac (P v b j) :=
  profile_induction_for packet (fun _ h=>packet_sound bt (h.trans maxZ))
    (fun _ h=>skip_iff bt (h.trans maxZ)) cut f P init step

end
end LegendreP2.DyadicRosserSchedule
