module

public import LegendreP2.RosserGroups

@[expose] public section

namespace LegendreP2.Rosser.Groups
open Finset
noncomputable section

/-- The last reachable cardinality for a uniform group before the first
failed upper-sieve gate. It is even at an upper root and odd at a lower root. -/
def depth (v : ℕ) (b : Bool) (j : ℕ) :=
  let q:=(j-1)/v
  if b then 2*((q-1)/2) else 2*((q-2)/2)+1

def phase (b : Bool) (i : ℕ) := if i%2=0 then b else !b

private theorem phase_succ (b : Bool) (i : ℕ) : phase b (i+1)=phase (!b) i := by
  by_cases ev:i%2=0 <;> simp [phase,ev,show (i+1)%2=0 ↔ ¬i%2=0 by omega]

private theorem sub_div (a v : ℕ) (pos : 0<v) : (a-v)/v=a/v-1 := by
  by_cases l:a<v
  · rw [Nat.sub_eq_zero_of_le l.le,Nat.zero_div,Nat.div_eq_of_lt l]
  · obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le (le_of_not_gt l)
    rw [Nat.add_sub_cancel_left,Nat.add_comm v b,Nat.add_div_right _ pos];simp

private theorem threshold {v j : ℕ} (pos : 0<v) (h : 0<j) (k : ℕ) :
    k*v<j ↔ k≤(j-1)/v := by rw [Nat.le_div_iff_mul_le pos];omega

theorem depth_step (v : ℕ) (pos : 0<v) (b : Bool) (j : ℕ) :
    depth v b j=if gate v b j then depth v (!b) (j-v)+1 else 0 := by
  have q : (j-v-1)/v=(j-1)/v-1 := by rw [show j-v-1=j-1-v by omega,sub_div _ _ pos]
  cases b
  · simp [gate,depth,q];omega
  · by_cases pass:3*v<j
    · have first:3≤(j-1)/v := (threshold pos (by omega) 3).mp pass
      simp [gate,depth,pass,q];omega
    · have first:(j-1)/v<3 := by
        by_cases j0:j=0
        · simp [j0]
        · exact lt_of_not_ge (fun x=>pass ((threshold pos (by omega) 3).mpr x))
      simp [gate,depth,pass];omega

theorem layer_formula (v : ℕ) (hv : 0<v) (c : ℝ) (f : Table) (i : ℕ) (b : Bool) (j : ℕ) :
    path v c f i b j =
      if i≤depth v b j then c^i*f (phase b i) (j-i*v) else 0 := by
  induction i generalizing b j with
  | zero=>simp [path,phase]
  | succ i ih=>
    by_cases pass:gate v b j
    · rw [path,move,if_pos pass,ih,depth_step v hv b j,if_pos pass]
      simp only [Nat.succ_le_succ_iff,phase_succ,pow_succ,Nat.succ_mul]
      rw [show j-(i*v+v)=j-v-i*v by omega]
      split_ifs <;>ring
    · rw [path,move,if_neg pass,depth_step v hv b j,if_neg pass,if_neg (by omega)]

/-- The integer threshold in add_score_coefficients, including its sole
exempt layer, the first selection from the lower sieve. -/
theorem cpp_gate {v j n : ℕ} (hv : 0<v) (hn : 0<n) (b : Bool) :
    n≤depth v b j ↔
      ((n=1 ∧ b=false) ∨ (n+1+(if n%2=b.toNat then 1 else 0))*v<j) := by
  by_cases zero:j=0
  · subst j;cases b <;>simp [depth] <;>omega
  · rw [threshold hv (by omega)]
    cases b <;> simp [depth] <;> split_ifs <;> omega

theorem first_failure {v j n : ℕ} (hv : 0<v) (hn : 0<n) (b : Bool) :
    n=depth v b j+1 ↔
      n%2=b.toNat ∧ (n≤2 ∨ n*v<j) ∧ j≤(n+2)*v := by
  by_cases zero:j=0
  · subst j;cases b <;> simp [depth] <;> omega
  · rw [threshold hv (by omega)]
    have hi : j≤(n+2)*v ↔ (j-1)/v<n+2 := by
      have th:=threshold (j:=j) hv (by omega) (n+2);omega
    rw [hi];cases b <;>simp [depth] <;> omega

end
end LegendreP2.Rosser.Groups
