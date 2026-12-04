import OppermannP2.HalfTerminalQuadraticStage
import OppermannP2.HalfJointHard

/-! The original terminal wheel, with one extra grid word for the physical half-length. -/

namespace OppermannP2.HalfTerminalQuadratic

open Finset LegendreP2 LegendreP2.FiniteSieve
open HalfJoint (signed hardMass width)
open HalfGreaves.Recurrence (actual_mass hardWeight)
open Greaves.Wheel.Full (primes classes ceilings)
open private edge_pow from LegendreP2.FiniteGroups

def terminalWheel : Table := Greaves.Wheel.Full.seed (fun s => Grid.upper ((s:ℤ)-33536)+1)

private theorem terminal_grid_bound {n lower upper d s : ℕ} {P : Finset ℕ}
    (large : 2^60 ≤ n) (fit : lower ≤ 33536) (row : InFiniteScore lower upper n)
    (cell : TerminalCell lower P d s) :
    (Grid.Q:ℝ)*((d:ℝ)/width n) ≤ (Grid.upper ((s:ℤ)-33536):ℝ)+1 := by
  let H := width n
  let N := (n:ℝ)+1
  let u := s-(33536-lower)
  let x := Cutpoints.edge ((s:ℝ)-33536)
  have hl : (2:ℝ)^60 ≤ n := by exact_mod_cast large
  have hH : (n:ℝ)-1 ≤ H := by
    have size : n ≤ (2*halfRadius n)+1 := by unfold halfRadius; omega
    have real : (n:ℝ) ≤ H+1 := by
      unfold H width
      exact_mod_cast size
    linarith only [real]
  have hN : 0 < N := by dsimp [N]; positivity
  have hn : 0 < (n:ℝ)-1 := by
    linarith only [hl, (by norm_num : (1:ℝ) < 2^60)]
  have hHp : 0 < H := hn.trans_le hH
  have bx : 0 ≤ x := by unfold x Cutpoints.edge; positivity
  have ratio : (d:ℝ)/N ≤ x := by
    have nLower : Cutpoints.edge lower ≤ N := by
      apply le_of_pow_le_pow_left₀ (n:=128) (by decide) hN.le
      rw [edge_pow]
      dsimp [N]
      exact_mod_cast row.1
    have dUpper := (scored_iff d u).mp cell.score
    have divided : (d:ℝ)/N ≤ Cutpoints.edge u/Cutpoints.edge lower :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by unfold Cutpoints.edge; positivity) nLower |>.trans
      (div_le_div_of_nonneg_right dUpper (by unfold Cutpoints.edge; positivity))
    refine divided.trans_eq ?_
    simp only [Cutpoints.edge,x,←Real.rpow_sub (by norm_num : (0:ℝ)<2)]
    congr 1
    unfold u
    push_cast [Nat.cast_sub cell.starts,Nat.cast_sub fit]
    ring
  have cap : x ≤ 32 := by
    have live : s ≤ 33536+511 := cell.live
    have bound : (s:ℝ) ≤ 33536+511 := by exact_mod_cast live
    unfold x Cutpoints.edge
    calc
      _ ≤ (2:ℝ)^(5:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [bound])
      _ = 32 := by norm_num
  have factor : N/H ≤ 1+2/((n:ℝ)-1) := by
    refine (div_le_div_of_nonneg_left hN.le hn hH).trans_eq ?_
    unfold N
    field_simp <;> ring
  have huge : 64*(Grid.Q:ℝ) ≤ (n:ℝ)-1 := by
    have bound : (64:ℝ)*Grid.Q+1 ≤ 2^60 := by norm_num [Grid.Q]
    linarith only [bound,hl]
  have small : (Grid.Q:ℝ)*x*(2/((n:ℝ)-1)) ≤ 1 := by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hn).mpr
    have charge := mul_le_mul_of_nonneg_left cap (show 0 ≤ 2*(Grid.Q:ℝ) by positivity)
    linarith only [huge,charge]
  have step : (d:ℝ)/H = ((d:ℝ)/N)*(N/H) := by field_simp
  have grid : (Grid.Q:ℝ)*x ≤ Grid.upper ((s:ℤ)-33536) := by
    simpa only [x,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat] using Grid.upper_bound ((s:ℤ)-33536)
  change (Grid.Q:ℝ)*((d:ℝ)/H) ≤ _
  rw [step]
  calc
    _ ≤ (Grid.Q:ℝ)*(x*(N/H)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ratio (by positivity)) (Nat.cast_nonneg _)
    _ ≤ (Grid.Q:ℝ)*(x*(1+2/((n:ℝ)-1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left factor bx) (Nat.cast_nonneg _)
    _ = (Grid.Q:ℝ)*x+(Grid.Q:ℝ)*x*(2/((n:ℝ)-1)) := by ring
    _ ≤ _ := add_le_add grid small

/-- The unprocessed wheel bounds apply to both true half-window tents. -/
theorem terminalWheel_sound {n A lower upper d s : ℕ} (large : 2^60 ≤ n)
    (fit : lower ≤ 33536) (row : InFiniteScore lower upper n) (cell : TerminalCell lower primes d s) :
    hardMass Grid.Q n A d primes ≤ terminalWheel.pos s ∧ -hardMass Grid.Q n A d primes ≤ terminalWheel.neg s := by
  have divisors (p : ℕ) (hp : p∈primes) : p ∣ 2310 := by
    simp only [Greaves.Wheel.Full.primes,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> decide
  have prime (p : ℕ) (hp : p∈primes) : p.Prime := by
    simp only [Greaves.Wheel.Full.primes,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> decide
  have positive : (0:ℝ) < halfRadius n := by
    exact_mod_cast (by unfold halfRadius; omega : 0<halfRadius n)
  have dp : (0:ℝ)<d := Nat.cast_pos.mpr cell.modulus_pos
  have lengthPos : 0<width n := by dsimp [width]; push_cast; positivity
  let v := Grid.upper ((s:ℤ)-33536)+1
  have radius : (Grid.Q:ℝ)*((d:ℝ)/width n) ≤ (v:ℝ) := by
    dsimp only [v]
    rw [Nat.cast_add,Nat.cast_one]
    exact terminal_grid_bound large fit row cell
  rw [←mul_div_assoc,div_le_iff₀ lengthPos] at radius
  have scaled : (Grid.Q:ℝ) ≤ 2*((halfRadius n:ℝ)/d)*v := by
    rw [show 2*((halfRadius n:ℝ)/d)*v=2*(halfRadius n:ℝ)*v/d by ring,le_div_iff₀ dp]
    push_cast [width] at radius
    linarith only [radius]
  have bounds := ceilings (div_pos positive dp) (((A+halfRadius n:ℕ):ℝ)/d) scaled
  have eq := actual_mass (a:=A) positive cell.modulus_pos (W:=2310) (by decide) primes divisors prime cell.coprime
  change _ = Greaves.Wheel.mass 2310 classes _ _ / _ at eq
  have main : hardMass Grid.Q n A d primes = (Grid.Q:ℝ)*HalfGreaves.Recurrence.softMass
      (SieveMass.halfInterval n A) (width n) d (hardWeight n A primes) := by
    unfold hardMass signed HalfGreaves.Recurrence.softMass
    simp only [sign,ite_true,one_mul]
    ring
  rw [main,eq]
  constructor
  · simpa [terminalWheel,Greaves.Wheel.Full.seed,v,mul_div_assoc] using bounds.1
  · simpa [terminalWheel,Greaves.Wheel.Full.seed,v,mul_div_assoc] using bounds.2

#print axioms terminalWheel_sound

end OppermannP2.HalfTerminalQuadratic
