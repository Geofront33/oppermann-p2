import OppermannP2.HalfJointRepeatedFactors
import OppermannP2.HalfTerminalFiveConclusion
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! Directed integer repeated-factor budget for the low five-column rows. -/

namespace OppermannP2.HalfTerminalFive

open Finset LegendreP2 HalfJoint
open Greaves (score score_mono)
open LegendreP2.Joint (marked)
open LegendreP2.PrimeSquareDensity (smallPrimes)
open SievePointwise (halfSupport)
open HalfGreaves (peakWeight)
open Elementary (up)
open private base_readout from OppermannP2.HalfTerminalFiveConclusion
open scoped Classical

set_option maxRecDepth 9000
set_option maxHeartbeats 2400000

def earlyWidthFloor (lo : ℕ) : ℕ := 2^(lo/128)-2

def earlyRebate (hi : ℕ) : ℕ := hi-1248

private theorem earlyWidthFloor_le {lo hi n : ℕ} (band : InFiniteScore lo hi n) :
    earlyWidthFloor lo ≤ 2*halfRadius n := by
  have lower : (2:ℕ)^(lo/128) ≤ n+1 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 128 ≠ 0)).mp
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.div_mul_le_self lo 128)).trans band.1
  unfold earlyWidthFloor halfRadius
  omega

private theorem score_mul_nat {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    score (a*b:ℕ) = score a+score b := by
  rw [Nat.cast_mul,score, Real.logb_mul (by exact_mod_cast ha.ne') (by exact_mod_cast hb.ne')]
  unfold score
  ring

private theorem score_pow_nat (p k : ℕ) : score (p^k:ℕ) = k*score p := by
  simp only [Nat.cast_pow, score, Real.logb_pow, mul_left_comm]

private theorem repeated_score_lower {n lo hi p : ℕ} (hn : 2 ≤ n) (hlo : 64 ≤ lo)
    (band : InFiniteScore lo hi n) (pp : p.Prime) (big : n^2+2*n < p^3) :
    ((2*lo-128:ℕ):ℝ)/3 ≤ score p := by
  have near : (n+1)^2 ≤ 2*p^3 := by nlinarith only [big,hn]
  have two : score (2:ℕ)=128 := by norm_num [score]
  have init : (lo:ℝ) ≤ score (n+1:ℕ) := by
    have h := score_mono (x:=(((2:ℕ)^lo:ℕ):ℝ)) (by positivity)
      (show (((2:ℕ)^lo:ℕ):ℝ)≤(((n+1)^128:ℕ):ℝ) by exact_mod_cast band.1)
    rw [score_pow_nat,score_pow_nat,two] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h]
  have rise := score_mono (x:=((n+1)^2:ℕ)) (by positivity)
    (show ((n+1)^2:ℕ) ≤ ((2*p^3:ℕ):ℝ) by exact_mod_cast near)
  rw [score_pow_nat,score_mul_nat (by decide : 0 < 2) (pow_pos pp.pos _),
    score_pow_nat,two] at rise
  norm_num only [Nat.cast_ofNat] at rise
  push_cast [Nat.cast_sub (by omega : 128≤2*lo)]
  linarith only [init,rise]

private theorem nthRoot_upper {n lo hi T d : ℕ} (dpos : d ≠ 0)
    (band : InFiniteScore lo hi n) (check : 2^(2*hi) < (T+1)^(128*d)) :
    Nat.nthRoot d (n^2+2*n) ≤ T := by
  have upper : n^2+2*n ≤ (n+1)^2 := by nlinarith
  have cap := (Nat.pow_le_pow_left upper 128).trans
    (show ((n+1)^2)^128 ≤ (2:ℕ)^(2*hi) by
      have bound := Nat.pow_le_pow_left band.2 2
      simpa only [←pow_mul,Nat.mul_comm 2 128,Nat.mul_comm hi 2] using bound)
  apply Nat.le_of_lt_succ
  apply (Nat.nthRoot_lt_iff dpos).mpr
  apply (Nat.pow_lt_pow_iff_left (by decide : 128 ≠ 0)).mp
  simpa only [←pow_mul,Nat.mul_comm d 128] using cap.trans_lt check

def repeatedWordAt (z trim numerator denominator lo hi H₀ count₂ count₃ : ℕ) : ℕ :=
  let Y := hi-trim
  let rebate := hi-3*trim
  let endpoints := 3*rebate+2*(3*Y-(2*lo-128))
  up (2*Grid.Q*numerator) (denominator*Y) +
    up (2*Grid.Q*endpoints*count₂) (6*1001*H₀*Y) +
    up (Grid.Q*rebate) (Y*(z-1)^2) +
    up (4*Grid.Q*rebate*count₃) (1001*H₀*Y)

theorem width_of_power_floor {n lo hi H₀ : ℕ} (band : InFiniteScore lo hi n)
    (checked : (H₀+2)^128 ≤ 2^lo) : H₀ ≤ 2*halfRadius n := by
  have enough := (Nat.pow_le_pow_iff_left (by decide : 128 ≠ 0)).mp (checked.trans band.1)
  unfold halfRadius
  omega

theorem repeated_word_at_sound_sub_p2_mass {n A z trim numerator denominator lo hi H₀ R₂ R₃ count₂ count₃ : ℕ}
    (large : 2 ≤ z) (lower : 256 ≤ lo) (rowTrim : 3*trim ≤ lo) (order : lo ≤ hi)
    (band : InFiniteScore lo hi n)
    (origin : ((2*trim:ℕ):ℝ) < score z)
    (square : ∀ T : ℕ, squareSum z (2*hi:ℕ) (hi-trim:ℕ) T ≤ (numerator:ℝ)/denominator)
    (denPos : 0 < denominator) (floorPos : 0 < H₀)
    (floorWidth : H₀ ≤ 2*halfRadius n)
    (cubeRoot : 2^(2*hi) < (R₂+1)^(128*3)) (fourthRoot : 2^(2*hi) < (R₃+1)^(128*4))
    (pairs : ((smallPrimes (z:ℝ) R₂).card:ℝ) ≤ (count₂:ℝ)/1001)
    (cubes : ((smallPrimes (z:ℝ) R₃).card:ℝ) ≤ (count₃:ℝ)/1001)
    (cofactors : Finset ℕ)
    (allowed : ∀ m ∈ halfSupport n A (z:ℝ), ∀ q : ℕ, 0 < q → q ≤ R₃ → q ∣ m → q ∈ cofactors)
    (largeCubes : (cofactors.card:ℝ) ≤ (count₃:ℝ)/1001)
    (inside : ∀ m ∈ halfSupport n A (z:ℝ), n^2 < m ∧ m < (n+1)^2) :
    (Grid.Q:ℝ)/«width» n/(hi-trim:ℕ)*
      (netMass n A (z:ℝ) (2*hi:ℕ) (hi-trim:ℕ) - (hi-3*trim:ℕ)*p2TentMass n A (z:ℝ))
      ≤ repeatedWordAt z trim numerator denominator lo hi H₀ count₂ count₃ := by
  let T₂ := Nat.nthRoot 3 (n^2+2*n)
  let T₃ := Nat.nthRoot 4 (n^2+2*n)
  let H := 2*halfRadius n
  let Y := hi-trim
  let rebate := hi-3*trim
  let L : ℝ := ((2*lo-128:ℕ):ℝ)/3
  let V : ℝ := 2*trim
  have zPos : (1:ℝ) < z := by exact_mod_cast (by omega : 1<z)
  have zr : (↑(z-1):ℝ)=(z:ℝ)-1 := by
    simpa only [Nat.cast_one] using
      (Nat.cast_sub (by omega : 1 ≤ z) : (↑(z-1):ℝ)=(z:ℝ)-(↑(1:ℕ):ℝ))
  have zSub : 0 < z-1 := by omega
  have h₀ : (0:ℝ) < H₀ := by exact_mod_cast floorPos
  have h : (0:ℝ) < H := by exact_mod_cast floorPos.trans_le floorWidth
  have hle : (H₀:ℝ) ≤ H := by exact_mod_cast floorWidth
  have yPos : 0 < Y := by dsimp [Y]; omega
  have y : (0:ℝ) < Y := by exact_mod_cast yPos
  have rCast : (rebate:ℝ)=(Y:ℝ)-V := by
    dsimp [rebate,Y,V]
    push_cast [Nat.cast_sub (by omega : 3*trim≤hi),Nat.cast_sub (by omega : trim≤hi)]
    ring
  have jCast : ((2*hi:ℕ):ℝ)=2*(Y:ℝ)+V := by
    dsimp [Y,V]
    push_cast [Nat.cast_sub (by omega : trim≤hi)]
    ring
  have yNat : 2*trim ≤ Y := by dsimp [Y]; omega
  have yEnough : V ≤ Y := by dsimp [V]; exact_mod_cast yNat
  have nMin : 2 ≤ n := by
    have pos : 0 < H := floorPos.trans_le floorWidth
    unfold H halfRadius at pos
    omega
  have height : score (n^2+2*n:ℕ) ≤ 2*(Y:ℝ)+V := by
    have bound := HalfGreaves.row_height nMin band (by omega)
    rw [Nat.cast_sub (by omega : 128≤hi)] at bound
    have castY : (Y:ℝ)=(hi:ℝ)-trim := Nat.cast_sub (by omega : trim ≤ hi)
    rw [castY]
    dsimp [V]
    norm_num1 at bound
    linarith only [bound]
  have cap₂ : T₂ ≤ R₂ := nthRoot_upper (by decide) band cubeRoot
  have cap₃ : T₃ ≤ R₃ := nthRoot_upper (by decide) band fourthRoot
  have monotone (l r : ℕ) (hr : l ≤ r) : smallPrimes (z:ℝ) l ⊆ smallPrimes (z:ℝ) r := by
    intro p hp
    obtain ⟨bounds,conditions⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp bounds).1,(mem_Icc.mp bounds).2.trans hr⟩,conditions⟩
  have pairsActual : ((smallPrimes (z:ℝ) T₂).card:ℝ) ≤ (count₂:ℝ)/1001 :=
    (show ((smallPrimes (z:ℝ) T₂).card:ℝ) ≤ (smallPrimes (z:ℝ) R₂).card by
      exact_mod_cast card_le_card (monotone T₂ R₂ cap₂)).trans pairs
  have cubesActual : ((smallPrimes (z:ℝ) T₃).card:ℝ) ≤ (count₃:ℝ)/1001 :=
    (show ((smallPrimes (z:ℝ) T₃).card:ℝ) ≤ (smallPrimes (z:ℝ) R₃).card by
      exact_mod_cast card_le_card (monotone T₃ R₃ cap₃)).trans cubes
  have sq : squareSum (z:ℝ) (2*(Y:ℝ)+V) Y T₂ ≤ (numerator:ℝ)/denominator := by
    rw [←jCast]
    exact square T₂
  have strict : V < score z := by simpa only [V,Nat.cast_mul,Nat.cast_ofNat] using origin
  have net := net_le_repeated_budget_sub_p2_mass (n:=n) (a:=A) (z:=z) (Y:=(Y:ℝ))
    (V:=V) (L:=L) (C₂:=(count₂:ℝ)/1001) (C₃:=(count₃:ℝ)/1001)
    nMin large yEnough y.le strict height inside
    (Nat.lt_pow_nthRoot_add_one (by decide) _) (Nat.lt_pow_nthRoot_add_one (by decide) _)
    (fun p pp big=>repeated_score_lower nMin (by omega) band pp
      ((Nat.nthRoot_lt_iff (by decide)).mp big))
    pairsActual cubesActual cofactors
    (fun m hm q qp qle div=>allowed m hm q qp (qle.trans cap₃) div) largeCubes sq
  change netMass n A (z:ℝ) (2*(Y:ℝ)+V) Y - ((Y:ℝ)-V)*p2TentMass n A (z:ℝ) ≤
    2*(H:ℝ)*((numerator:ℝ)/denominator) + ((Y:ℝ)-V+2*max 0 ((Y:ℝ)-L))*((count₂:ℝ)/1001) +
      ((Y:ℝ)-V)*H/((z:ℝ)-1)^2+4*((Y:ℝ)-V)*((count₃:ℝ)/1001) at net
  rw [←jCast,←rCast] at net
  have deficit : 2*max 0 ((Y:ℝ)-L) = (2*(3*Y-(2*lo-128)):ℕ)/3 := by
    have subtract : 2*lo-128 ≤ 3*Y := by dsimp [Y]; omega
    have expr : ((3*Y-(2*lo-128):ℕ):ℝ)=3*(Y:ℝ)-((2*lo-128:ℕ):ℝ) := by
      push_cast only [Nat.cast_sub subtract, Nat.cast_mul, Nat.cast_ofNat]
    have nn : 0≤(Y:ℝ)-L := by
      dsimp [L]
      linarith only [expr,Nat.cast_nonneg (α:=ℝ) (3*Y-(2*lo-128))]
    rw [max_eq_right nn,Nat.cast_mul,Nat.cast_ofNat,expr]
    unfold L
    ring
  have coeff : (rebate:ℝ)+2*max 0 ((Y:ℝ)-L) =
      ((3*rebate+2*(3*Y-(2*lo-128)):ℕ):ℝ)/3 := by rw [deficit]; push_cast; ring
  rw [coeff] at net
  have scale := mul_le_mul_of_nonneg_left net
    (show (0:ℝ) ≤ (Grid.Q:ℝ)/H/Y by positivity)
  change ((Grid.Q:ℝ)/H/Y)*(netMass n A (z:ℝ) (2*hi:ℕ) Y-(rebate:ℝ)*p2TentMass n A (z:ℝ)) ≤ _
  refine scale.trans ?_
  let endpoint : ℕ := 3*rebate+2*(3*Y-(2*lo-128))
  have squareMain := LegendreP2.FiniteTriangle.up_real (2*Grid.Q*numerator) (denominator*Y) (by positivity)
  have squareEnd := LegendreP2.FiniteTriangle.up_real (2*Grid.Q*endpoint*count₂) (6*1001*H₀*Y)
    (by positivity)
  have cubeMain := LegendreP2.FiniteTriangle.up_real (Grid.Q*rebate) (Y*(z-1)^2) (by positivity)
  have cubeEnd := LegendreP2.FiniteTriangle.up_real (4*Grid.Q*rebate*count₃) (1001*H₀*Y)
    (by positivity)
  have win : (1:ℝ)/H ≤ 1/H₀ := one_div_le_one_div_of_le h₀ hle
  have phaseSquare := mul_le_mul_of_nonneg_left win
    (show (0:ℝ)≤(2*(Grid.Q:ℝ)*endpoint*count₂)/(6*1001*Y) by positivity)
  have phaseCube := mul_le_mul_of_nonneg_left win
    (show (0:ℝ)≤(4*(Grid.Q:ℝ)*rebate*count₃)/(1001*Y) by positivity)
  unfold repeatedWordAt
  change _ ≤ ((up (2*Grid.Q*numerator) (denominator*Y) +
    up (2*Grid.Q*endpoint*count₂) (6*1001*H₀*Y) +
    up (Grid.Q*rebate) (Y*(z-1)^2) + up (4*Grid.Q*rebate*count₃) (1001*H₀*Y):ℕ):ℝ)
  push_cast at squareMain squareEnd cubeMain cubeEnd ⊢
  rw [zr] at cubeMain
  calc
    _ = (2*(Grid.Q:ℝ)*numerator)/(denominator*Y) +
        (2*(Grid.Q:ℝ)*endpoint*count₂)/(6*1001*Y)*(1/H) +
        ((Grid.Q:ℝ)*rebate)/(Y*(z-1)^2) +
        (4*(Grid.Q:ℝ)*rebate*count₃)/(1001*Y)*(1/H) := by
      dsimp only [endpoint]
      push_cast
      field_simp [h.ne',y.ne',ne_of_gt (Nat.cast_pos.mpr denPos : (0:ℝ)<denominator),sub_ne_zero.mpr zPos.ne']
      ring
    _ ≤ (2*(Grid.Q:ℝ)*numerator)/(denominator*Y) +
        (2*(Grid.Q:ℝ)*endpoint*count₂)/(6*1001*Y)*(1/H₀) +
        ((Grid.Q:ℝ)*rebate)/(Y*(z-1)^2) +
        (4*(Grid.Q:ℝ)*rebate*count₃)/(1001*Y)*(1/H₀) := by
      linarith only [phaseSquare,phaseCube]
    _ ≤ _ := by
      rw [show (2*(Grid.Q:ℝ)*endpoint*count₂)/(6*1001*Y)*(1/H₀) =
        (2*(Grid.Q:ℝ)*endpoint*count₂)/(6*1001*H₀*Y) by ring,
        show (4*(Grid.Q:ℝ)*rebate*count₃)/(1001*Y)*(1/H₀) =
          (4*(Grid.Q:ℝ)*rebate*count₃)/(1001*H₀*Y) by ring]
      norm_num1
      exact add_le_add (add_le_add (add_le_add squareMain squareEnd) cubeMain) cubeEnd

theorem repeated_word_at_sound {n A z trim numerator denominator lo hi H₀ R₂ R₃ count₂ count₃ : ℕ}
    (large : 2 ≤ z) (lower : 256 ≤ lo) (rowTrim : 3*trim ≤ lo) (order : lo ≤ hi)
    (band : InFiniteScore lo hi n)
    (origin : ((2*trim:ℕ):ℝ) < score z)
    (square : ∀ T : ℕ, squareSum z (2*hi:ℕ) (hi-trim:ℕ) T ≤ (numerator:ℝ)/denominator)
    (denPos : 0 < denominator) (floorPos : 0 < H₀)
    (floorWidth : H₀ ≤ 2*halfRadius n)
    (cubeRoot : 2^(2*hi) < (R₂+1)^(128*3)) (fourthRoot : 2^(2*hi) < (R₃+1)^(128*4))
    (pairs : ((smallPrimes (z:ℝ) R₂).card:ℝ) ≤ (count₂:ℝ)/1001)
    (cubes : ((smallPrimes (z:ℝ) R₃).card:ℝ) ≤ (count₃:ℝ)/1001)
    (cofactors : Finset ℕ)
    (allowed : ∀ m ∈ halfSupport n A (z:ℝ), ∀ q : ℕ, 0 < q → q ≤ R₃ → q ∣ m → q ∈ cofactors)
    (largeCubes : (cofactors.card:ℝ) ≤ (count₃:ℝ)/1001)
    (inside : ∀ m ∈ halfSupport n A (z:ℝ), n^2 < m ∧ m < (n+1)^2)
    (failed : ∀ m ∈ halfSupport n A (z:ℝ), ¬ IsP2 m) :
    (Grid.Q:ℝ)/«width» n/(hi-trim:ℕ)*netMass n A (z:ℝ) (2*hi:ℕ) (hi-trim:ℕ)
      ≤ repeatedWordAt z trim numerator denominator lo hi H₀ count₂ count₃ := by
  classical
  have empty : (halfSupport n A (z:ℝ)).filter IsP2 = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun m h => failed m (mem_filter.mp h).1 (mem_filter.mp h).2
  have bounded := repeated_word_at_sound_sub_p2_mass large lower rowTrim order band origin square
    denPos floorPos floorWidth cubeRoot fourthRoot pairs cubes cofactors allowed largeCubes inside
  simpa only [p2TentMass,empty,sum_empty,mul_zero,sub_zero] using bounded

/-- Integer bounds with a common coefficient for the two open half-intervals. -/
def TentCountAt (divisor n : ℕ) : Prop :=
  2*halfRadius n ≤ divisor*(((Ioo (n^2) (n*(n+1))).filter IsP2).card) ∧
    2*halfRadius n ≤ divisor*(((Ioo (n*(n+1)) ((n+1)^2)).filter IsP2).card)

def ScaledTentCountAt (reserve Y rebate n : ℕ) : Prop :=
  reserve*(2*halfRadius n)*Y ≤ 2*Grid.Q*rebate*(((Ioo (n^2) (n*(n+1))).filter IsP2).card) ∧
    reserve*(2*halfRadius n)*Y ≤ 2*Grid.Q*rebate*(((Ioo (n*(n+1)) ((n+1)^2)).filter IsP2).card)

theorem TentCountAt.of_scaled {divisor n Y rebate reserve : ℕ}
    (pos : 0 < reserve*Y) (ratio : 2*Grid.Q*rebate ≤ divisor*reserve*Y)
    (bounds : ScaledTentCountAt reserve Y rebate n) : TentCountAt divisor n := by
  have atSide {count : ℕ} (upper : reserve*(2*halfRadius n)*Y ≤ 2*Grid.Q*rebate*count) :
      2*halfRadius n ≤ divisor*count := by
    apply (Nat.mul_le_mul_left_iff pos).mp
    calc
      reserve*Y*(2*halfRadius n) = reserve*(2*halfRadius n)*Y := by ac_rfl
      _ ≤ 2*Grid.Q*rebate*count := upper
      _ ≤ (divisor*reserve*Y)*count := Nat.mul_le_mul_right count ratio
      _ = reserve*Y*(divisor*count) := by ac_rfl
  exact ⟨atSide bounds.1,atSide bounds.2⟩

theorem tentCountAt_mono {d₁ d₂ n : ℕ} (order : d₁ ≤ d₂) (paid : TentCountAt d₁ n) :
    TentCountAt d₂ n :=
  ⟨paid.1.trans (Nat.mul_le_mul_right _ order),paid.2.trans (Nat.mul_le_mul_right _ order)⟩

theorem tentCountAcross {lo mid hi divisor : ℕ}
    (left : ∀ {n}, InFiniteScore lo mid n → TentCountAt divisor n)
    (right : ∀ {n}, InFiniteScore mid hi n → TentCountAt divisor n) {n}
    (band : InFiniteScore lo hi n) : TentCountAt divisor n := by
  by_cases first : (n+1)^128 ≤ 2^mid
  · exact left ⟨band.1,first⟩
  · exact right ⟨(lt_of_not_ge first).le,band.2⟩

theorem ScaledTentCountAt.holdsAt {reserve Y rebate n : ℕ}
    (pos : 0 < reserve*(2*halfRadius n)*Y) (counts : ScaledTentCountAt reserve Y rebate n) :
    HoldsAt n := by
  have witness {a b : ℕ} (bound : reserve*(2*halfRadius n)*Y ≤
      2*Grid.Q*rebate*(((Ioo a b).filter IsP2).card)) :
      ∃ m : ℕ, a < m ∧ m < b ∧ IsP2 m := by
    have positive : 0 < ((Ioo a b).filter IsP2).card := Nat.pos_of_ne_zero (fun zero =>
      (Nat.not_le_of_lt pos) (by simpa only [zero,Nat.mul_zero] using bound))
    obtain ⟨m,hm⟩ := card_pos.mp positive
    obtain ⟨interval,p2⟩ := mem_filter.mp hm
    exact ⟨m,(mem_Ioo.mp interval).1,(mem_Ioo.mp interval).2,p2⟩
  exact ⟨witness counts.1,witness counts.2⟩

theorem scaledCounts_of_repeated_debits {n Y rebate gross cost repeated reserve : ℕ} {J z : ℝ}
    (hn : 2 ≤ n) (yPos : 0 < (Y:ℝ)) (rebateEq : 3*(Y:ℝ)-J=rebate)
    (room : cost+repeated+reserve ≤ gross)
    (base : ∀ A, A=n^2 ∨ A=n*(n+1) →
      (gross:ℝ) ≤ (Grid.Q:ℝ)/width n*(∑ m ∈ halfSupport n A z,peakWeight n A m)*rebate/Y)
    (marks : ∀ A, A=n^2 ∨ A=n*(n+1) →
      (Grid.Q:ℝ)/width n*(∑ m ∈ halfSupport n A z,peakWeight n A m*marked J Y m)/Y ≤ cost)
    (repeats : ∀ A, A=n^2 ∨ A=n*(n+1) →
      (∀ m ∈ halfSupport n A z, n^2 < m ∧ m < (n+1)^2) →
      (Grid.Q:ℝ)/width n/Y*(netMass n A z J Y-rebate*p2TentMass n A z) ≤ repeated) :
    ScaledTentCountAt reserve Y rebate n := by
  have left m (hm : m ∈ halfSupport n (n^2) z) :=
    lower_halfTent_support hn ((halfTent_pos_iff hn).mpr (SievePointwise.mem_halfSupport.mp hm).1)
  have right m (hm : m ∈ halfSupport n (n*(n+1)) z) :=
    upper_halfTent_support hn ((halfTent_pos_iff hn).mpr (SievePointwise.mem_halfSupport.mp hm).1)
  have bound (A : ℕ) (side : A=n^2 ∨ A=n*(n+1))
      (inside : ∀ m ∈ halfSupport n A z, n^2 < m ∧ m < (n+1)^2) :
      reserve*(2*halfRadius n)*Y ≤ 2*Grid.Q*rebate*(((halfSupport n A z).filter IsP2).card) := by
    have net : (gross:ℝ)-(cost:ℝ) ≤ (Grid.Q:ℝ)/width n/Y*netMass n A z J Y := by
      convert sub_le_sub (base A side) (marks A side) using 1
      rw [netMass,rebateEq]
      ring
    have loss := repeats A side inside
    rw [mul_sub] at loss
    have budget : (cost:ℝ)+repeated+reserve ≤ gross := by exact_mod_cast room
    have weight : (reserve:ℝ) ≤ (Grid.Q:ℝ)/width n/Y*(rebate*p2TentMass n A z) := by
      linarith only [net,loss,budget]
    have supportCount : p2TentMass n A z ≤ 2*(((halfSupport n A z).filter IsP2).card:ℝ) := by
      unfold p2TentMass
      calc
        _ ≤ ∑ _ ∈ (halfSupport n A z).filter IsP2, (2:ℝ) :=
          sum_le_sum (fun m _ => HalfGreaves.peak_le_two n A m)
        _ = _ := by simp [sum_const,nsmul_eq_mul,mul_comm]
    have wPos : (0:ℝ) < width n := by
      change (0:ℝ) < ((2*halfRadius n:ℕ):ℝ)
      exact_mod_cast (show 0 < 2*halfRadius n by unfold halfRadius; omega)
    have scaled := weight.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left supportCount (Nat.cast_nonneg rebate)) (by positivity))
    have identity (C : ℝ) : (Grid.Q:ℝ)/width n/Y*(rebate*(2*C)) =
        (2*Grid.Q*rebate*C)/(width n*Y) := by ring
    rw [identity] at scaled
    have multiplied := (le_div_iff₀ (mul_pos wPos yPos)).mp scaled
    have wide : width n = ((2*halfRadius n:ℕ):ℝ) := rfl
    rw [wide, ←mul_assoc] at multiplied
    exact_mod_cast multiplied
  have leftSub : (halfSupport n (n^2) z).filter IsP2 ⊆ (Ioo (n^2) (n*(n+1))).filter IsP2 := by
    intro m hm
    exact mem_filter.mpr ⟨mem_Ioo.mpr (left m (mem_filter.mp hm).1),(mem_filter.mp hm).2⟩
  have rightSub : (halfSupport n (n*(n+1)) z).filter IsP2 ⊆ (Ioo (n*(n+1)) ((n+1)^2)).filter IsP2 := by
    intro m hm
    exact mem_filter.mpr ⟨mem_Ioo.mpr (right m (mem_filter.mp hm).1),(mem_filter.mp hm).2⟩
  exact ⟨(bound _ (Or.inl rfl) (fun q hq => ⟨(left q hq).1,(left q hq).2.trans (nested_endpoints n).2⟩)).trans
      (Nat.mul_le_mul_left _ (card_le_card leftSub)),
    (bound _ (Or.inr rfl) (fun q hq => ⟨lt_of_le_of_lt (nested_endpoints n).1 (right q hq).1,(right q hq).2⟩)).trans
      (Nat.mul_le_mul_left _ (card_le_card rightSub))⟩

def earlyRepeatedWord (lo hi count₂ count₃ : ℕ) : ℕ :=
  repeatedWordAt 8192 416 1088 (5*8192) lo hi (earlyWidthFloor lo) count₂ count₃

/-- The row counts may be certified at their worst-case integer roots.
Each count numerator represents an upper bound divided by 1001. -/
theorem early_repeated_word_sound_sub_p2_mass {n A lo hi R₂ R₃ count₂ count₃ : ℕ}
    (lower : 3328 ≤ lo) (order : lo ≤ hi) (band : InFiniteScore lo hi n)
    (cubeRoot : 2^(2*hi) < (R₂+1)^(128*3)) (fourthRoot : 2^(2*hi) < (R₃+1)^(128*4))
    (pairs : ((smallPrimes 8192 R₂).card:ℝ) ≤ (count₂:ℝ)/1001)
    (cubes : ((smallPrimes 8192 R₃).card:ℝ) ≤ (count₃:ℝ)/1001)
    (cofactors : Finset ℕ)
    (allowed : ∀ m ∈ halfSupport n A 8192, ∀ q : ℕ, 0 < q → q ≤ R₃ → q ∣ m → q ∈ cofactors)
    (largeCubes : (cofactors.card:ℝ) ≤ (count₃:ℝ)/1001)
    (inside : ∀ m ∈ halfSupport n A 8192, n^2 < m ∧ m < (n+1)^2) :
    (Grid.Q:ℝ)/«width» n/(hi-416:ℕ)*
      (netMass n A 8192 (2*hi:ℕ) (hi-416:ℕ)-earlyRebate hi*p2TentMass n A 8192)
      ≤ earlyRepeatedWord lo hi count₂ count₃ := by
  have widthPos : 0 < earlyWidthFloor lo := by
    unfold earlyWidthFloor
    have big : (4:ℕ) ≤ 2^(lo/128) :=
      Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 2 ≤ lo/128)
    omega
  have strict : (832:ℝ) < score (8192:ℕ) := by
    rw [show ((8192:ℕ):ℝ)=(2:ℝ)^13 by norm_num, HalfGreaves.score_pow_two]
    norm_num
  have square (T : ℕ) : squareSum 8192 (2*hi:ℕ) (hi-416:ℕ) T ≤ 1088/(5*8192:ℝ) := by
    have castY : (((hi-416):ℕ):ℝ)=(hi:ℝ)-416 := Nat.cast_sub (by omega : 416 ≤ hi)
    have rebate : ((2*hi:ℕ):ℝ)-2*(((hi-416):ℕ):ℝ)=832 := by
      rw [castY]
      push_cast
      ring
    have raw := weighted_prime_bound (J:=((2*hi:ℕ):ℝ)) (Y:=((hi-416:ℕ):ℝ)) (b:=13)
      (by decide) (by rw [rebate]; norm_num) (smallPrimes 8192 T)
      (fun _ hp => (mem_filter.mp hp).2.1) (fun p hp => by
        have lo : (8192:ℝ) ≤ p := (mem_filter.mp hp).2.2
        exact_mod_cast lo)
    rw [rebate,show (128:ℝ)*((13:ℕ):ℝ)-832+256=1088 by norm_num] at raw
    simpa only [squareSum,Nat.cast_ofNat,show (2:ℝ)^13=8192 by norm_num] using raw
  exact repeated_word_at_sound_sub_p2_mass (z:=8192) (trim:=416) (numerator:=1088) (denominator:=5*8192)
    (by decide) (by omega) (by omega) order band (by exact_mod_cast strict)
    (fun T=>by simpa only [Nat.cast_mul,Nat.cast_ofNat] using square T)
    (by decide) widthPos (earlyWidthFloor_le band) cubeRoot fourthRoot pairs cubes cofactors
    allowed largeCubes inside

/-- The stage-zero margin counts distinct witnesses in both open half-intervals. -/
theorem scaledCountAt_of_early_repeated_debits {n lo hi R₂ R₃ count₂ count₃ cost reserve : ℕ}
    (lower : 3328 ≤ lo) (order : lo ≤ hi) (band : InFiniteScore lo hi n)
    (hard : ∀ A, A=n^2 ∨ A=n*(n+1) →
      HalfTerminalQuadratic.HardReplay.Sound n A (lo-1) ((8192:ℕ).primesBelow)
        HalfTerminalQuadratic.HardReplay.Through1664.output)
    (cubeRoot : 2^(2*hi) < (R₂+1)^(128*3)) (fourthRoot : 2^(2*hi) < (R₃+1)^(128*4))
    (pairs : ((smallPrimes 8192 R₂).card:ℝ) ≤ (count₂:ℝ)/1001)
    (cubes : ((smallPrimes 8192 R₃).card:ℝ) ≤ (count₃:ℝ)/1001)
    (cofactors : Finset ℕ)
    (allowed : ∀ A, A=n^2 ∨ A=n*(n+1) → ∀ m ∈ halfSupport n A 8192,
      ∀ q : ℕ, 0 < q → q ≤ R₃ → q ∣ m → q ∈ cofactors)
    (largeCubes : (cofactors.card:ℝ) ≤ (count₃:ℝ)/1001)
    (debit : ∀ A, A=n^2 ∨ A=n*(n+1) →
      (Grid.Q:ℝ)/width n*(∑ m ∈ halfSupport n A 8192,peakWeight n A m*
        marked (2*hi:ℕ) (hi-416:ℕ) m)/(hi-416:ℕ) ≤ cost)
    (room : cost+earlyRepeatedWord lo hi count₂ count₃+reserve ≤
      grossWord (baseWord (lo-1)) hi (hi-416)) :
    ScaledTentCountAt reserve (hi-416) (earlyRebate hi) n := by
  let Y := hi-416
  let rebate := earlyRebate hi
  have nMin : 2 ≤ n := by
    have len := earlyWidthFloor_le band
    have room : (4:ℕ) ≤ 2^(lo/128) :=
      Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 2 ≤ lo/128)
    unfold earlyWidthFloor halfRadius at len
    omega
  have yPos : 0 < (Y:ℝ) := by exact_mod_cast (show 0<Y by dsimp [Y]; omega)
  have rebateEq : 3*(Y:ℝ)-((2*hi:ℕ):ℝ)=(rebate:ℝ) := by
    dsimp [Y,rebate,earlyRebate]
    push_cast [Nat.cast_sub (by omega : 416≤hi),Nat.cast_sub (by omega : 1248≤hi)]
    ring
  have nom : 3*Y-2*hi=rebate := by dsimp [Y,rebate,earlyRebate]; omega
  have baseRounding : (grossWord (baseWord (lo-1)) hi Y:ℝ) ≤
      (baseWord (lo-1):ℝ)*rebate/Y := by
    apply (le_div_iff₀ yPos).mpr
    exact_mod_cast (show grossWord (baseWord (lo-1)) hi Y * Y ≤ baseWord (lo-1)*rebate by
      rw [grossWord,nom]
      exact Nat.div_mul_le_self _ _)
  refine scaledCounts_of_repeated_debits (z:=8192) nMin yPos rebateEq room ?_ debit ?_
  · intro A side
    have coarse := base_readout (hard A side)
    exact baseRounding.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right coarse (Nat.cast_nonneg rebate)) yPos.le)
  · intro A side inside
    exact early_repeated_word_sound_sub_p2_mass lower order band cubeRoot fourthRoot pairs cubes
      cofactors (allowed A side) largeCubes inside

#print axioms scaledCountAt_of_early_repeated_debits
#print axioms early_repeated_word_sound_sub_p2_mass
#print axioms repeated_word_at_sound

end OppermannP2.HalfTerminalFive
