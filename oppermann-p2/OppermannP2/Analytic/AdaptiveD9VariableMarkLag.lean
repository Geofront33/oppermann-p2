import OppermannP2.Analytic.AdaptiveD9VariableMarkGeometry
import OppermannP2.Analytic.D9MarkedLagWords

/-! Apply a common choice of D7 lag factors to the variable-cutoff marked rectangles. -/

namespace OppermannP2.AdaptiveD9VariableMarkGeometry

open Finset Real LegendreP2 BrunBudget WeightedMarkedCell WeightedMarkedRectangle
open LegendreP2.DyadicPrimeMass (Theta4)
open FineD9 (markedBitLo markedBitHi)
open HalfTable (quarterPrefix)
open AdaptiveSecondRectangle (modulusBin)
open AdaptiveD9RepricedCells (Valid)
open private wordWithTighterLag from OppermannP2.Analytic.D9MarkedLagWords
open private markWeight_le from OppermannP2.Analytic.AdaptiveD9VariableMarkGeometry
open private clipped_prime_facts from OppermannP2.Analytic.AdaptivePairD6AggregatePrice

set_option Elab.async false

private theorem axis_bounds {Z Y i j r : ℕ} (zlo : 190 ≤ Z) (zy : Z < Y)
    (hi : i ∈ Icc (Z/4) ((Y-1)/4)) {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : AdaptiveSupport.Brackets (quarterPrefix Z) rows) :
    47 ≤ i ∧ marks Z Y i ⊆ Ico (2^i) (2*2^i) ∧
      (∀ p∈marks Z Y i, p.Prime) ∧
      modulusBin rows j r ⊆ Ico (2^r) (2*2^r) ∧
      (∀ d∈modulusBin rows j r, Squarefree d) := by
  obtain ⟨imin,lo,order,_,_⟩ := bit_bounds zlo zy hi
  obtain ⟨box,prime⟩ := clipped_prime_facts (k:=i) (by omega : 16 < markedBitLo Z i) order.le
    (le_max_right ..) (min_le_right ..)
  have positive (d : ℕ) (hd : d ∈ AdaptiveWindow.moduli (rows true j)) : 0 < d :=
    (AdaptivePairAxis.smooth_moduli brackets true j hd).1
  exact ⟨imin,box,prime,AdaptivePairDensity.box positive r,
    fun d hd => AdaptivePairDensity.squarefree brackets true (mem_filter.mp hd).1⟩

theorem cell_sound_with_lag_modes (tighten tightNorm separate : Bool) (theta : Theta4) {n A a Z Y i j r rho : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : 2^a ≤ (n^2+2*n)^4) (amin : 1956 ≤ a)
    (zlo : 190 ≤ Z) (zy : Z < Y) (hi : i ∈ Icc (Z/4) ((Y-1)/4)) (iCap : i ≤ 4096)
    {rows : Bool → ℕ → Finset (Finset ℕ)} (brackets : AdaptiveSupport.Brackets (quarterPrefix Z) rows)
    (count : ((modulusBin rows j r).card:ℝ) ≤ value rho*((2^r:ℕ):ℝ))
    (m : Method) (legal : Valid a i r m) :
    |halfTentRectangle n A (modulusBin rows j r) (marks Z Y i)
      AdaptiveWindow.sign (markWeight Z Y i)| / sqrt ((n:ℝ)^2+2*n) ≤ value (wordWithLagModes tighten tightNorm separate i r rho m) := by
  cases tighten
  · change _ ≤ value (m.word i r rho)
    exact cell_sound (i:=i) (j:=j) (r:=r) (rho:=rho) theta hn hA height amin zlo zy hi iCap brackets count m legal
  · cases m with
    | early =>
      simp only [wordWithLagModes,ite_true,wordWithTighterLag]
      exact cell_sound (i:=i) (j:=j) (r:=r) (rho:=rho) theta hn hA height amin zlo zy hi iCap brackets count .early legal
    | direct l q =>
      simp only [wordWithLagModes,ite_true,wordWithTighterLag]
      exact cell_sound (i:=i) (j:=j) (r:=r) (rho:=rho) theta hn hA height amin zlo zy hi iCap brackets count (.direct l q) legal
    | completeModulus powers =>
      simp only [wordWithLagModes,ite_true,wordWithTighterLag]
      exact cell_sound (i:=i) (j:=j) (r:=r) (rho:=rho) theta hn hA height amin zlo zy hi iCap brackets count
        (.completeModulus powers) legal
    | completePrime powers =>
      simp only [wordWithLagModes,ite_true,wordWithTighterLag]
      exact cell_sound (i:=i) (j:=j) (r:=r) (rho:=rho) theta hn hA height amin zlo zy hi iCap brackets count
        (.completePrime powers) legal
    | truncateModulus length powers =>
      obtain ⟨imin,box,prime,db,sq⟩ := axis_bounds zlo zy hi (j:=j) (r:=r) brackets
      simp only [wordWithLagModes,ite_true,wordWithTighterLag]
      exact d7_modulus_squarefree_with_modes tightNorm separate (a:=a) (i:=i) (r:=r) (j:=length) (rho:=rho) theta hn hA height imin legal.1
        (marks Z Y i) (modulusBin rows j r) (markWeight Z Y i) AdaptiveWindow.sign box db prime sq
        (fun _ hp => markWeight_le zlo zy hi hp) (fun d _ => (AdaptiveWindow.abs_sign d).le) count legal.2
    | truncatePrime length lag powers =>
      obtain ⟨imin,box,prime,db,sq⟩ := axis_bounds zlo zy hi (j:=j) (r:=r) brackets
      simp only [wordWithLagModes,ite_true,wordWithTighterLag]
      exact d7_prime_selberg_with_modes tightNorm separate (a:=a) (i:=i) (r:=r) (j:=length) (rho:=rho) theta hn hA height imin
        legal.1 legal.2.1 (legal.2.1.trans iCap)
        (marks Z Y i) (modulusBin rows j r) (markWeight Z Y i) AdaptiveWindow.sign
        box db prime sq (fun _ hp => markWeight_le zlo zy hi hp)
        (fun d _ => (AdaptiveWindow.abs_sign d).le) count legal.2.2.1

theorem cell_sound_with_lag_norm (tighten tightNorm : Bool) (theta : Theta4) {n A a Z Y i j r rho : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : 2^a ≤ (n^2+2*n)^4) (amin : 1956 ≤ a)
    (zlo : 190 ≤ Z) (zy : Z < Y) (hi : i ∈ Icc (Z/4) ((Y-1)/4)) (iCap : i ≤ 4096)
    {rows : Bool → ℕ → Finset (Finset ℕ)} (brackets : AdaptiveSupport.Brackets (quarterPrefix Z) rows)
    (count : ((modulusBin rows j r).card:ℝ) ≤ value rho*((2^r:ℕ):ℝ))
    (m : Method) (legal : Valid a i r m) :
    |halfTentRectangle n A (modulusBin rows j r) (marks Z Y i)
      AdaptiveWindow.sign (markWeight Z Y i)| / sqrt ((n:ℝ)^2+2*n) ≤ value (wordWithLagNorm tighten tightNorm i r rho m) :=
  cell_sound_with_lag_modes tighten tightNorm false theta hn hA height amin zlo zy hi iCap brackets count m legal

theorem cell_sound_with_lag (tighten : Bool) (theta : Theta4) {n A a Z Y i j r rho : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : 2^a ≤ (n^2+2*n)^4) (amin : 1956 ≤ a)
    (zlo : 190 ≤ Z) (zy : Z < Y) (hi : i ∈ Icc (Z/4) ((Y-1)/4)) (iCap : i ≤ 4096)
    {rows : Bool → ℕ → Finset (Finset ℕ)} (brackets : AdaptiveSupport.Brackets (quarterPrefix Z) rows)
    (count : ((modulusBin rows j r).card:ℝ) ≤ value rho*((2^r:ℕ):ℝ))
    (m : Method) (legal : Valid a i r m) :
    |halfTentRectangle n A (modulusBin rows j r) (marks Z Y i)
      AdaptiveWindow.sign (markWeight Z Y i)| / sqrt ((n:ℝ)^2+2*n) ≤ value (wordWithLag tighten i r rho m) :=
  cell_sound_with_lag_norm tighten false theta hn hA height amin zlo zy hi iCap brackets count m legal

#print axioms cell_sound_with_lag
#print axioms cell_sound_with_lag_norm
#print axioms cell_sound_with_lag_modes

end OppermannP2.AdaptiveD9VariableMarkGeometry
