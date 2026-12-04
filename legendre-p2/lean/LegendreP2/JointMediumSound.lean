module

public import LegendreP2.JointRuleSound
public import LegendreP2.JointLookup

@[expose] public section

namespace LegendreP2.Joint.Packed
open FiniteSieve FiniteTriangle Greaves Cutpoints
open Simd (Agrees words)
open FiniteSieve.Packed (Pair)
noncomputable section
set_option maxHeartbeats 680000
set_option maxRecDepth 10000

private theorem transition_data {baseW : Pair} {s next : State} {i : ℕ}
    (h : update baseW s (group i)=some next) :
    ∃c₁ c₂, Simd.stage words (count-1) (First.compressed (group i)) s.hard=some next.hard ∧
      SimdWords.checkedMulDiv count s.hard.a ((group i).high 1) true=some c₁ ∧
      SimdWords.checkedMulDiv count s.hard.a ((group i).high 2) true=some c₂ ∧
      ∀m≤1,∀u,(rule (group i) m u).run count coords (regs baseW s next.hard c₁ c₂)=some (next.word m u) := by
  simp only [update,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at h
  obtain ⟨after,ha,c₁,h₁,c₂,h₂,up,hu,down,hd,r,hr,t,ht,rfl⟩:=h
  refine ⟨c₁,c₂,ha,h₁,h₂,?_⟩
  intro m hm u
  interval_cases m <;> cases u
  · exact hd
  · exact hu
  · exact ht
  · exact hr

theorem all_stages {C : ℝ} (hd : Dusart56 C) {n low : ℕ} (lo : 4096≤low) (hi : low≤E)
    (hl : 2^low≤(n+1)^128) (i : ℕ) (lt : i≤96) :
    Agrees words (count-1) (strideTable 4 (flow E i)) (snapshot i).hard ∧
      StateSound n low i (snapshot i) := by
  have first : Agrees words (count-1) (strideTable 4 (flow E 0)) Joint25600.Hard7.output := Joint25600.hard_agree
  have baseOK:=empty_bounds hd lo hi hl first
  induction i with
  | zero =>
    have ini : start Joint25600.Hard7.output=some (snapshot 0):=Seed.transition
    refine ⟨?_,start_sound baseOK ini⟩
    exact first
  | succ i ih =>
    obtain ⟨ag,ss⟩:=ih (by omega)
    obtain ⟨c₁,c₂,sh,h₁,h₂,columns⟩:=transition_data (snapshot_next i (by omega))
    have next:=flow_agree_next i ag sh
    have eh:=empty_bounds hd lo hi hl ag
    have en:=empty_bounds hd lo hi hl next
    refine ⟨next,?_⟩
    intro d x m cl hm anchor u
    rw [Expr.run_get _ _ cl.live (coords_get cl.live) (columns m hm u)]
    exact rule_sound hd h₁ h₂ baseOK eh en ss cl hm anchor u

end
end LegendreP2.Joint.Packed
