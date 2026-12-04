module

public import Mathlib.Data.Real.Basic
public import Lean.Elab.Term

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.Certificate

abbrev Row := ℕ × ℕ × ℕ

def valid (stop minimum : ℕ) : ℕ → List Row → Bool
  | lo, [] => lo == stop
  | lo, (a, b, k) :: rest =>
    lo == a && a < b && minimum ≤ k && valid stop minimum b rest

theorem covers {lo stop minimum : ℕ} {rows : List Row}
    (ok : valid stop minimum lo rows = true) (x : ℝ)
    (hx : lo ≤ x) (hstop : x < stop) :
    ∃ a b k : ℕ, (a, b, k) ∈ rows ∧ a ≤ x ∧ x < b ∧ minimum ≤ k := by
  induction rows generalizing lo with
  | nil =>
    simp [valid] at ok
    exact False.elim ((not_lt_of_ge (ok ▸ hx)) hstop)
  | cons row rest ih =>
    rcases row with ⟨a,b,k⟩
    simp [valid, Bool.and_eq_true] at ok
    rcases ok with ⟨⟨⟨rfl, _⟩, hk⟩, hr⟩
    by_cases hxb : x < b
    · exact ⟨_, _, _, List.mem_cons_self, hx, hxb, hk⟩
    · obtain ⟨a', b', k', hm, ha, hb, hk'⟩ := ih hr (le_of_not_gt hxb)
      exact ⟨a', b', k', List.mem_cons_of_mem _ hm, ha, hb, hk'⟩

/-- Elaborate the numeric records as literal kernel terms. The last line is the
    verifier's textual summary. It plays no role in the proof. -/
elab "readRows% " source:term : term => do
  let e ← Lean.Elab.Term.elabTerm source (some (Lean.mkConst ``String))
  let .lit (.strVal s) := e | throwError "expected the text of a certificate"
  let lines := s.trimAscii.toString.splitOn "\n"
  unless (lines.getLast?.any fun l => l.startsWith "Verified " || l.startsWith "Quarter intervals ") do
    throwError "missing certificate summary"
  let rows ← lines.dropLast.mapM fun line => do
    let [a,b,k] := line.splitOn " " | throwError "malformed certificate line: {line}"
    let some u := a.toNat? | throwError "invalid lower endpoint"
    let some v := b.toNat? | throwError "invalid upper endpoint"
    let some w := k.toNat? | throwError "invalid numerator"
    pure (u, v, w)
  return Lean.toExpr rows

def finiteRows : List Row := readRows% (include_str ".."/".."/"implicit_sieve.rows")
def dyadicRows : List Row := readRows% (include_str ".."/".."/"weighted_support.rows")

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem finite_table : valid 33552 65208709 28160 finiteRows = true := by decide +kernel
theorem dyadic_table : valid 3824 765060848 2096 dyadicRows = true := by decide +kernel

theorem finite_min_attained : (33376, 33408, 65208709) ∈ finiteRows := by decide +kernel
theorem dyadic_min_attained : (2099, 2100, 765060848) ∈ dyadicRows := by decide +kernel

theorem table_sizes : finiteRows.length = 108 ∧ dyadicRows.length = 540 := by decide +kernel

end LegendreP2.Certificate
