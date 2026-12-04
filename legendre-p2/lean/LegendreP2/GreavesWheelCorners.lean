module

public import LegendreP2.GreavesWheelTraceEnd
public import LegendreP2.GreavesWheelBitset

@[expose] public section

namespace LegendreP2.Greaves.Wheel.Full
open FiniteSieve SimdWords
set_option maxRecDepth 120000
set_option maxHeartbeats 800000
attribute [local irreducible] pointWord points

private theorem run_append {a n m : ℕ} {u v w : Wave}
    (p : run a n u=some v) (q : run (a+n) m v=some w) : run a (n+m) u=some w :=
  @join_wave pointWord 4622 4622 lower upper a n m u v w p q

private theorem completed : run 0 4621 startWave=some End.output :=
  @run_append 0 32 4589 startWave Start.output End.output Start.verified End.verified

private theorem convert_corners (P : Finset ℤ) (lo hi : ℕ→ℕ)
    (first : lo 0=0) (rest : ∀r : ℕ, 0 < r → r ≤ 4621 → ∀ i : ℕ, i < 4622 → lo r ≤ height P i r ∧ height P i r ≤ hi r)
    (v : ℕ) (hv : v<2*2310+2) (u : ℕ) (hu : u<2*2310+2) :
    (lo v:ℤ)≤cornersAt P u v ∧ cornersAt P u v≤(hi v:ℤ) := by
  rw [←height_corners]
  by_cases z : v=0
  · subst v;rw [height_zero,first];simp
  exact_mod_cast rest v (by omega) (by omega) u (by omega)

private theorem height_bounds {B : ℕ} (P : Finset ℤ) (lo hi : ℕ→ℕ) (v : Wave)
    (hb : ∀i, digit B i=hit P (-(4622:ℤ)+i))
    (capacity : (4622+2)*(P.card+2)<radix)
    (sz : ∀j,lo j<radix ∧ hi j<radix)
    (p : waveRun B 4622 4622 lo hi 0 4621 (initial B 4622 4622)=some v) :
    ∀r : ℕ,0 < r → r ≤ 4621 → ∀ i : ℕ, i < 4622 → lo r ≤ height P i r ∧ height P i r ≤ hi r :=
  (@checked_radii P B 4622 4622 0 4621 (initial B 4622 4622) v lo hi hb capacity (by decide)
    (fun j _=>sz j) (initial_spec P 4622 4622 hb) p).2

theorem all_corners (v : ℕ) (bv : v<2*2310+2) (u : ℕ) (au : u<2*2310+2) :
    (lower v:ℤ)≤cornersAt points u v ∧ cornersAt points u v≤(upper v:ℤ) :=
  convert_corners points lower upper (by rfl)
    (@height_bounds pointWord points lower upper End.output point_spec capacity sizes completed) v bv u au

private theorem phase_of_corners {W : ℕ} (wp : 0<W) (R P : Finset ℤ) (e : P=tile W R)
    (rng : ∀r∈R,0≤r ∧ r<(W:ℤ)) (l h : ℕ→ℕ)
    (corners : ∀v<2*W+2,∀u<2*W+2,(l v:ℤ)≤cornersAt P u v ∧ cornersAt P u v≤(h v:ℤ))
    {a c : ℝ} (a0 : 0≤a) (aw : a≤W) (c0 : 0≤c) (cw : c≤W) :
    let j:=⌊2*a⌋₊;let t:=2*a-j
    (1-t)*(l j:ℝ)+t*(l (j+1):ℝ)≤2*mass W R a c ∧
      2*mass W R a c≤(1-t)*(h j:ℝ)+t*(h (j+1):ℝ) := by
  subst P
  simpa only [Int.cast_natCast] using
    @interpolated W wp R rng (fun j=>(l j:ℤ)) (fun j=>(h j:ℤ)) corners a c a0 aw c0 cw

theorem phase {a c : ℝ} (a0 : 0≤a) (a1 : a≤2310) (c0 : 0≤c) (c1 : c≤2310) :
    let j:=⌊2*a⌋₊;let t:=2*a-j
    (1-t)*(lower j:ℝ)+t*(lower (j+1):ℝ)≤2*mass 2310 classes a c ∧
      2*mass 2310 classes a c≤(1-t)*(upper j:ℝ)+t*(upper (j+1):ℝ) :=
  @phase_of_corners 2310 (by decide) classes points (by unfold points;rfl)
    classes_range lower upper all_corners a c a0 a1 c0 c1

end LegendreP2.Greaves.Wheel.Full
