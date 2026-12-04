module

public import LegendreP2.GreavesFirstTrace

@[expose] public section

namespace LegendreP2.Greaves.First
open FiniteSieve Simd
open Packed (Pair)
set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

def projection (l : ℕ) (t : Table) := slice (strideTable 4 t) l

private theorem unstretch (g : Group) (align : 4∣g.score) : stretch 4 (compressed g)=g := by
  cases g with | mk s n lo hi =>
    simp only [stretch,compressed,Group.mk.injEq,and_true,true_and]
    exact Nat.mul_div_cancel' align

theorem projection_step {l : ℕ} (lbound : l≤shortTop) {g : Group} (align : 4∣g.score) (t : Table) :
    step Grid.Q (shortTop-l) (compressed g) (projection l t)=projection l (step Grid.Q top g t) := by
  have h := stride_step Grid.Q top (by decide : 0<4) (compressed g) t
  rw [unstretch g align] at h
  exact (step_slice Grid.Q shortTop (compressed g) (strideTable 4 t) lbound).trans
    (congrArg (fun tab=>slice tab l) h)

theorem stages_agree {l : ℕ} (lbound : l≤shortTop) (gs : List Group)
    (ok : ∀g∈gs,0<g.score ∧ 4∣g.score) {t : Table} {w out : Pair}
    (known : Agrees words (shortTop-l) (projection l t) w)
    (checked : stages (shortTop-l) gs w=some out) :
    Agrees words (shortTop-l) (projection l (gs.foldl (fun tab g=>step Grid.Q top g tab) t)) out := by
  induction gs generalizing t w with
  | nil => change some w=some out at checked; cases checked;exact known
  | cons g gs ih =>
    have hp := ok g (List.mem_cons_self ..)
    have positive : 0<(compressed g).score := by
      have z := Nat.mul_div_cancel' hp.2;change 0<g.score/4;omega
    change (stage words (shortTop-l) (compressed g) w >>= fun v=>stages (shortTop-l) gs v)=some out at checked
    obtain ⟨mid,hit,next⟩ := Option.bind_eq_some_iff.mp checked
    have ready := @stage_agrees words words_correct (shortTop-l) (compressed g) positive (projection l t) w mid known hit
    have e := projection_step (g:=g) lbound hp.2 t
    have r := Eq.mp (congrArg (fun s=>Agrees words (shortTop-l) s mid) e) ready
    have tailOK (b : Group) (hb : b∈gs) := ok b (List.mem_cons_of_mem g hb)
    simp only [List.foldl_cons]
    exact @ih tailOK (step Grid.Q top g t) mid r next

theorem head_agrees {t : Table} {w : Pair} (ag : Agrees words shortTop (strideTable 4 t) w)
    {l : ℕ} (lbound : l≤shortTop) :
    Agrees words (shortTop-l) (projection l t) ⟨SimdWords.drop w.a l,SimdWords.drop w.b l⟩ := by
  intro k hk
  have h := ag (l+k) (by omega)
  simpa only [projection,slice,wordTable,words,SimdWords.digit_drop] using h

theorem hard_final {w : Pair} (trace : hardAdvance 0 576 startWords=some w) :
    Agrees words shortTop (strideTable 4 hardTable) w := by
  have same : hardSegment 0 576=hard := by simp only [hardSegment,hard,Nat.zero_add]
  change stages shortTop ((hardSegment 0 576).map Descriptor.group) startWords=some w at trace
  rw [same] at trace
  have ok (g : Group) (hg : g∈hard.map Descriptor.group) : 0<g.score ∧ 4∣g.score := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hg
    change p∈(List.range 576).map (fun j=>cell (256+4*j) (260+4*j)) at hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    change 0<260+4*i ∧ 4∣260+4*i;omega
  have proj (s : Table) : projection 0 s=strideTable 4 s := by
    simp [projection,slice,strideTable]
  have init := Eq.mpr (congrArg (fun s=>Agrees words shortTop s startWords) (proj baseTable)) startWords_agrees
  have t := stages_agree (l:=0) (by decide) (hard.map Descriptor.group) ok init trace
  rw [proj,List.foldl_map] at t
  exact t

end LegendreP2.Greaves.First
