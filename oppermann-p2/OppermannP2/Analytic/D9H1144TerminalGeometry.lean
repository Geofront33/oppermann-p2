import OppermannP2.Analytic.D9H1144TerminalProfile
import OppermannP2.Analytic.D9D6MomentRuns
import OppermannP2.Analytic.D9D7MomentRuns

namespace OppermannP2.D9Terminal.H1144

open Finset Real BrunBudget BrunLag D9CoarseProfile
open BrunMarkedAdapter (sieveSign sieveSign_abs_le)
open D9TerminalFirst (primeDensityWord)
open LegendreP2.DyadicPrimeMass (Theta4)
open private D9Terminal.modulus_box D9Terminal.prime_box D9Terminal.prime_count
  D9Terminal.prime_mem D9Terminal.unitWeight D9Terminal.unitWeight_abs from
    OppermannP2.Analytic.D9TerminalSpatial
open private D9TerminalFirst.swap from OppermannP2.Analytic.D9TerminalSpatial1837

set_option Elab.async false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000

private theorem q_checked :
    (List.range' 115 428).all (fun i => decide (30 ≤ (level i+3)/4)) = true := by
  decide +kernel

theorem terminal_q_large {i : ℕ} (hi : i ∈ Ico 115 543) : 30 ≤ (level i+3)/4 :=
  of_decide_eq_true (List.all_eq_true.mp q_checked i (List.mem_range'_1.mpr (mem_Ico.mp hi)))

noncomputable def terminalDensity (i k : ℕ) : ℝ := value (groupedDensity (terminalGroup i) k)

noncomputable def terminalLoss (n A i : ℕ) : ℝ :=
  ∑ k ∈ range 13, |halfTentRectangle n A (moduliInBit anchor (level i) (lastBit (level i)-k))
    (primesInBit anchor i) sieveSign (D9Terminal.unitWeight anchor i)| / sqrt ((n:ℝ)^2+2*n)

theorem terminalLoss_interval {n A i : ℕ} (hi : i ∈ Ico 115 543) :
    (∑ r ∈ Ico ((level i+3)/4-15) (lastBit (level i)+1),
      |halfTentRectangle n A (moduliInBit anchor (level i) r) (primesInBit anchor i)
        sieveSign (D9Terminal.unitWeight anchor i)| / sqrt ((n:ℝ)^2+2*n)) =
      terminalLoss n A i := by
  have q := terminal_q_large hi
  simpa only [terminalLoss,lastBit,Nat.sub_sub] using
    sum_terminal_channels (q := (level i+3)/4) (first := 3) (last := 15)
      (by decide) (by omega) (fun r =>
        |halfTentRectangle n A (moduliInBit anchor (level i) r) (primesInBit anchor i)
          sieveSign (D9Terminal.unitWeight anchor i)| / sqrt ((n:ℝ)^2+2*n))

/-- The four endpoint expressions from the common 13-channel estimate. -/
noncomputable def terminalPrice (i mode shift eta : ℕ) : ℝ :=
  let last := lastBit (level i)
  let d := terminalDensity i
  let rho := value (primeDensityWord i)
  match mode with
  | 1 =>
    d6MomentCharge 13 (sqrt ∘ d) d (fun k => d k^(3/4:ℝ)) rho
      (2.55*binaryPower ((diagonalNumerator last i last 4576:ℝ)/8))
      (6.60*binaryPower ((positiveNumerator last i last 4576:ℝ)/32))
      (27.82*binaryPower ((negativeNumerator last i last 4576:ℝ)/32)) (1/2) 1 1
  | 2 =>
    d6MomentCharge 13 (sqrt ∘ d) (sqrt ∘ d) (sqrt ∘ d) rho
      (2.55*binaryPower ((diagonalNumerator i last i 4576:ℝ)/8))
      (6.60*sqrt rho*binaryPower ((positiveNumerator i last i 4576:ℝ)/32))
      (27.82*rho^(1/4:ℝ)*binaryPower ((negativeNumerator i last i 4576:ℝ)/32)) 1 (1/2) 1
  | 3 =>
    d7MomentCharge 13 d rho (lengthFactor (last+1-13) shift)
      (diagonalPart last i shift 4576) (positivePart last i shift 4576 (4/15))
      (negativePart last i shift 4576 (4/3)) 1 (3/4) (5/4) ((eta:ℝ)/4)
  | _ =>
    d7MomentCharge 13 d rho (lengthFactor i shift)
      (diagonalPart i last shift 4576) (positivePart i last shift 4576 (originalPositive shift))
      (negativePart i last shift 4576 (min (4/3) ((2:ℝ)^(-(shift:ℝ)/8)+1600/(207*(shift:ℝ)))))
      1 (1/2) 1 ((eta:ℝ)/4)

theorem terminalLoss_le_price {n A i mode shift eta : ℕ} (theta : Theta4)
    (hn : 1999 ≤ n) (side : A=n^2 ∨ A=n*(n+1))
    (height : (2:ℕ)^4576 ≤ (n^2+2*n)^4) (hi : i ∈ Ico 115 543)
    (modeLo : 1 ≤ mode) (modeHi : mode ≤ 4)
    (ordinaryShift : mode=3 → shift ≤ lastBit (level i)+1-13)
    (primeShift : mode=4 → 1 ≤ shift ∧ shift ≤ i) :
    terminalLoss n A i ≤ terminalPrice i mode shift eta := by
  have q := terminal_q_large hi
  let last := lastBit (level i)
  have countFits : 13 ≤ last+1 := by unfold last lastBit; omega
  let density := terminalDensity i
  have d_nonneg (k : ℕ) (_ : k < 13) : 0 ≤ density k := by unfold density terminalDensity value; positivity
  let rho := value (primeDensityWord i)
  have rho_nonneg : 0 ≤ rho := by unfold rho value; positivity
  have wide : 160 ≤ anchor.cutoff := by decide
  have mark : i ∈ anchor.bits := hi
  let P := primesInBit anchor i
  let D (k : ℕ) := moduliInBit anchor (level i) (last-k)
  let w := D9Terminal.unitWeight anchor i
  have pCount : (P.card:ℝ) ≤ rho*((2^i:ℕ):ℝ) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using D9Terminal.prime_count theta wide mark
  have dCount (k : ℕ) (hk : k < 13) :
      ((D k).card:ℝ) ≤ density k*((2^(last-k):ℕ):ℝ) := by
    have count := terminal_modulus_count (anchor:=anchor) (level:=level i)
      (q:=(level i+3)/4) (channel:=k+3) (by decide : 4 < anchor.cutoff) (by omega)
      (by omega) (by omega) (by omega) physicalProfile
      (fun _ low high => physical_support theta low high (profile_level_fit i))
      (terminal_group_dominates hi hk)
    simpa [D,last,lastBit,density,terminalDensity,Nat.sub_sub,Nat.add_comm k 3] using count
  have pBox := D9Terminal.prime_box wide mark
  have dBox (k : ℕ) (_ : k < 13) := D9Terminal.modulus_box (a:=anchor) (j:=level i) (last-k)
  have pPrime (p : ℕ) (hp : p ∈ P) := (D9Terminal.prime_mem wide mark hp).1
  have pWeight (p : ℕ) (hp : p ∈ P) := D9Terminal.unitWeight_abs wide mark hp
  have dWeight (k : ℕ) (_ : k < 13) (m : ℕ) (_ : m ∈ D k) := sieveSign_abs_le m
  have sw : terminalLoss n A i =
      ∑ k ∈ range 13, |halfTentRectangle n A P (D k) w sieveSign| / sqrt ((n:ℝ)^2+2*n) := by
    unfold terminalLoss
    apply sum_congr rfl
    intro k _
    rw [D9TerminalFirst.swap n A]
  interval_cases mode
  · rw [sw]
    exact ordinary_d6_moment_run hn side height countFits P D w sieveSign pBox dBox pWeight dWeight
      density rho rho_nonneg d_nonneg pCount dCount
  · exact prime_d6_moment_run hn side height countFits D P sieveSign w dBox pBox dWeight pWeight
      density rho rho_nonneg d_nonneg dCount pCount
  · rw [sw]
    exact ordinary_d7_moment_run hn side height countFits (ordinaryShift rfl) P D w sieveSign
      pBox dBox pWeight dWeight density rho ((eta:ℝ)/4) rho_nonneg d_nonneg pCount dCount
  · obtain ⟨shiftPos,shiftFits⟩ := primeShift rfl
    have ih := mem_Ico.mp hi
    exact prime_d7_moment_run hn side (by omega : 2 ≤ i) shiftPos shiftFits (by omega)
      height countFits D P sieveSign w dBox pBox pPrime dWeight pWeight
      density rho ((eta:ℝ)/4) rho_nonneg d_nonneg dCount pCount

#print axioms terminalLoss_le_price

end OppermannP2.D9Terminal.H1144
