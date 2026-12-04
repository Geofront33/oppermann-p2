module

public import LegendreP2.DyadicSmoothData
public import LegendreP2.DyadicSmoothInduction
public import LegendreP2.DyadicSmoothSubset

@[expose] public section

namespace LegendreP2.DyadicSmooth.Mesh
open Finset Real

/-- Interpret an accepted mesh row using the explicit fourth-power theta
estimate, with its scale held fixed throughout all six divisions. -/
theorem entry_density (theta : DyadicPrimeMass.Theta4) {r : Entry} (pass : r.passes=true)
    {P : Finset ℕ} (prime : ∀ p∈P,p.Prime) {M : ℝ} (pos : 0<M)
    (height : (r.height:ℝ)≤log M) (smooth : ∀p∈P, log p≤(r.numerator:ℝ)/300*log M) :
    ((candidates M P).card:ℝ)/M ≤ (r.target:ℝ)/10000 := by
  let g := r.config
  obtain ⟨hc,cap,hs,hk,grid0,hY⟩ := Bool.and_eq_true_iff.mp pass |>.imp_right of_decide_eq_true
  change 0<g.Y at hY
  change 0<(r.height:ℚ) at hY
  change g.first≤24 at hk
  have hy : 0<(r.height:ℝ) := by exact_mod_cast hY
  let τ := log M/(r.height:ℝ)
  have dt : 1≤τ := (le_div_iff₀ hy).mpr (by simpa using height)
  have dtpos : 0<τ := by linarith
  have wform : (g.W:ℝ)=(r.height:ℝ)*r.numerator/300 := by
    dsimp [g,Entry.config,Config.W]
    push_cast
    ring
  have smooth' : ∀p∈P,log p≤τ*(g.W:ℝ) := by
    intro p hp
    apply (smooth p hp).trans_eq
    rw [wform]
    dsimp [τ]; field_simp
  have tbound (i : ℕ) (hi : i≤g.n) : 5≤g.t i ∧ g.t i≤g.W := by
    have e : g.first+g.n=24 := by dsimp [Config.n]; omega
    constructor
    · apply grid0.trans
      unfold Config.t
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left (Nat.zero_le i) g.first) hs.le
    · unfold Config.t Config.W
      apply mul_le_mul_of_nonneg_right _ hs.le
      exact_mod_cast (show g.first+i≤24 by omega)
  have w5 : (5:ℚ)≤g.W := (tbound 0 (Nat.zero_le _)).1.trans (tbound 0 (Nat.zero_le _)).2
  have full : ∑ p∈P, weight τ p ≤ (g.full:ℝ) := by
    have t1 := subset_full dtpos prime smooth'
    have t2 := scaled_total theta dt (Rat.cast_le.mpr w5)
    apply (t1.trans t2).trans
    have form := expUpper_sound (x:=g.W-1) (by linarith)
    push_cast at form
    dsimp [Config.full]
    push_cast
    norm_num only [Rat.cast_ofScientific]
    gcongr
  have tail (i : ℕ) (hi : i<g.n) :
      ∑ p∈P.filter (fun (p : ℕ) => τ*(g.t i:ℝ)<log p), weight τ p ≤ (g.tail i:ℝ) := by
    obtain ⟨first,last⟩ := tbound i hi.le
    have lo : (5:ℝ)≤g.t i := by exact_mod_cast first
    have up : (g.t i:ℝ)≤g.W := Rat.cast_le.mpr last
    apply (subset_tail dtpos up prime smooth').trans
    have bound := scaled_tail theta dt lo up
    apply bound.trans_eq
    norm_num [Config.tail]
  have y0 : g.y 0 = r.height := by simp [Config.y,g,Entry.config]
  have actual := checked_sound hc hs hk prime dt smooth' full tail (d:=6) (s:=0)
    (by decide) (by decide) (by erw [y0]; exact hY)
  apply (actual M pos (by rw [y0]; push_cast; dsimp [τ]; field_simp; exact le_rfl)).trans
  have casted : (r.data 6 0:ℝ) ≤ (((r.target:ℚ)/10000:ℚ):ℝ) := Rat.cast_le.mpr cap
  simpa using casted

/-- The cutoff may be any nonnegative real number. The candidate finset
contains exactly the squarefree integers in [M,2M) supported on primes ≤ z. -/
theorem entry_cutoff (theta : DyadicPrimeMass.Theta4) {r : Entry} (pass : r.passes=true)
    {M z : ℝ} (hM : 0<M) (hz : 0≤z) (height : (r.height:ℝ)≤log M)
    (smooth : z≤M^((r.numerator:ℝ)/300)) :
    ((candidates M (Nat.primesLE ⌊z⌋₊)).card:ℝ)/M ≤ (r.target:ℝ)/10000 := by
  apply entry_density theta pass (fun p hp => (Nat.mem_primesLE.mp hp).2) hM height
  intro p hp
  obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
  have pz : (p:ℝ)≤z := (Nat.le_floor_iff hz).mp le
  rw [Real.rpow_def_of_pos hM] at smooth
  rw [mul_comm]
  exact (log_le_iff_le_exp (by exact_mod_cast pr.pos)).mpr (pz.trans smooth)

end LegendreP2.DyadicSmooth.Mesh
