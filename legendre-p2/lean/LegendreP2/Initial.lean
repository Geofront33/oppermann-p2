module

public import LegendreP2.Finite
public import LegendreP2.ProofNumeral
public meta import LegendreP2.ProofNumeral
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.Initial

open FiniteCheck

/-- Factorial in balanced order. The height of the product expression is logarithmic. -/
def intervalProduct : ℕ → ℕ → ℕ
  | 0, a => a+1
  | k+1, a => intervalProduct k a * intervalProduct k (a+2^k)

theorem dvd_intervalProduct (k a x : ℕ) (ha : a < x) (hb : x ≤ a+2^k) :
    x ∣ intervalProduct k a := by
  induction k generalizing a with
  | zero =>
    simp at hb
    have hx : x = a+1 := by omega
    simp [intervalProduct, hx]
  | succ k ih =>
    rw [intervalProduct]
    by_cases h : x ≤ a+2^k
    · exact dvd_mul_of_dvd_left (ih a ha h) _
    · exact dvd_mul_of_dvd_right (ih _ (by omega) (by rw [pow_succ] at hb; omega)) _

/-- Each digit encodes a positive gap at most g. The lower endpoint is omitted. -/
def lastAnchor (g : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, x, _ => x
  | k+1, x, word => lastAnchor g k (x+word%g+1) (word/g)

def anchorProduct (g : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k+1, x, word =>
    let p := x+word%g+1
    p * anchorProduct g k p (word/g)

def HasAnchor (lo hi g prod : ℕ) :=
  ∀ x, lo ≤ x → x < hi → ∃ p, x < p ∧ p ≤ x+g ∧ p ∣ prod

theorem packed_sound {g : ℕ} (hg : 0 < g) (k lo w : ℕ) :
    HasAnchor lo (lastAnchor g k lo w) g (anchorProduct g k lo w) := by
  induction k generalizing lo w with
  | zero => simp [HasAnchor, lastAnchor]; omega
  | succ k ih =>
    let p := lo+w%g+1
    intro x h₁ h₂
    have hp : p ≤ lo+g := by have := Nat.mod_lt w hg; dsimp [p]; omega
    by_cases h : x < p
    · exact ⟨p,h,by omega, dvd_mul_right ..⟩
    · obtain ⟨q,hq,hq',hd⟩ := ih p (w/g) x (by omega) h₂
      exact ⟨q,hq,hq',dvd_mul_of_dvd_right hd _⟩

inductive GapTree where
  | block (count digits : ℕ)
  | split (middle : ℕ) (left right : GapTree)

def GapTree.product (g lo : ℕ) : GapTree → ℕ
  | .block k w => anchorProduct g k lo w
  | .split m l r => l.product g lo * r.product g m

def GapTree.covers (g lo hi : ℕ) : GapTree → Bool
  | .block k w => decide (hi ≤ lastAnchor g k lo w)
  | .split m l r => l.covers g lo m && r.covers g m hi

theorem GapTree.sound (tree : GapTree) {g : ℕ} (hg : 0 < g) (lo hi : ℕ)
    (valid : tree.covers g lo hi = true) : HasAnchor lo hi g (tree.product g lo) := by
  induction tree generalizing lo hi with
  | block k w =>
    intro x hlo hhi
    exact packed_sound hg k lo w x hlo (hhi.trans_le (of_decide_eq_true valid))
  | split mid l r il ir =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp valid
    intro x hlo hhi
    by_cases h : x < mid
    · obtain ⟨q,hq,hq',hd⟩ := il lo mid hl x hlo h
      exact ⟨q,hq,hq',dvd_mul_of_dvd_left hd _⟩
    · obtain ⟨q,hq,hq',hd⟩ := ir mid hi hr x (by omega) hhi
      exact ⟨q,hq,hq',dvd_mul_of_dvd_right hd _⟩

theorem window_of_coprime {lo hi g prod f : ℕ} (hg : 2 ≤ g)
    (a : HasAnchor lo hi g prod)
    (cover : ∀ d, 2 ≤ d → d ≤ (hi+g).sqrt → d ∣ f)
    (inv : ℕ) (coprime : (f*inv)%prod = 1) : PrimeWindow lo hi g := by
  intro t ht ht'
  by_cases ht0 : t = 0
  · exact ⟨2, Nat.prime_two, by omega, by omega⟩
  obtain ⟨q,hq,hq',hdiv⟩ := a t ht ht'
  refine ⟨q, Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩, hq, hq'⟩
  intro d hd hl hdq
  have hlim : q ≤ hi+g := by omega
  have hdf := cover d hd (hl.trans (Nat.sqrt_le_sqrt hlim))
  have hdp := hdq.trans hdiv
  have h := (Nat.dvd_mod_iff hdp).mpr (dvd_mul_of_dvd_left hdf inv)
  rw [coprime] at h
  have := Nat.dvd_one.mp h
  omega

theorem verify_window (lo hi g k : ℕ) (tree : GapTree) (inv : ℕ)
    (hg : 2 ≤ g) (lim : (hi+g).sqrt ≤ 2^k) (valid : tree.covers g lo hi = true)
    (coprime : (intervalProduct k 0 * inv) % tree.product g lo = 1) : PrimeWindow lo hi g :=
  window_of_coprime hg (tree.sound (by omega) lo hi valid)
    (fun d hd hl => dvd_intervalProduct k 0 d (by omega) (by simpa using hl.trans lim)) inv coprime

end LegendreP2.Initial

namespace LegendreP2.Initial

open Lean Elab Term

private def nibble (c : UInt8) : Nat :=
  if c ≤ 57 then c.toNat - 48 else c.toNat - 87

private partial def fromHexAux (chars : ByteArray) (lo hi : Nat) : Nat := Id.run do
  if hi-lo ≤ 12 then
    let mut v := 0
    for i in [lo:hi] do
      v := v*16+nibble chars[i]!
    return v
  let mid := lo+(hi-lo)/2
  return (fromHexAux chars lo mid <<< (4*(hi-mid))) + fromHexAux chars mid hi

private def fromHex (s : String) : Nat :=
  let a := s.toUTF8
  fromHexAux a 0 a.size

private def literalData (source : TSyntax `term) : TermElabM String := do
  let e ← elabTerm source (some (mkConst ``String))
  let .lit (.strVal s) := e | throwError "expected certificate contents"
  return s

private partial def mkTree (chunks : Array (Nat × Expr)) (lo hi : Nat) : Expr :=
  if hi-lo ≤ 1 then chunks[lo]!.2
  else
    let m := lo+(hi-lo)/2
    mkApp3 (mkConst ``GapTree.split) (mkNatLit chunks[m]!.1) (mkTree chunks lo m) (mkTree chunks m hi)

elab "primeGapTree% " source:term : term => do
  let lines := (← literalData source).splitOn "\n"
  let mut chunks : Array (Nat × Expr) := #[]
  for l in lines.drop 1 do
    unless l.isEmpty do
      let [a,k,w] := l.splitOn " " | throwError "bad gap block"
      let some x := a.toNat? | throwError "bad gap endpoint"
      let some n := k.toNat? | throwError "bad gap count"
      chunks := chunks.push (x,mkApp2 (mkConst ``GapTree.block) (mkNatLit n)
        (ProofNumeral.encode (fromHex w) 4096))
  if chunks.isEmpty then throwError "empty certificate"
  return mkTree chunks 0 chunks.size

elab "primeGapInverse% " source:term : term => do
  let first := ((← literalData source).splitOn "\n").head!
  return ProofNumeral.encode (fromHex first) 4096

end LegendreP2.Initial
