module

public import LegendreP2.GreavesSoftRowsTrace

@[expose] public section

namespace LegendreP2.Greaves.SoftRows
open FiniteSieve Simd
open First (compressed stages hard Descriptor hardSegment cell projection)
open Packed (Pair)
set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

private theorem unstretch (g : Group) (align : 4∣g.score) : stretch 4 (compressed g)=g := by
  cases g with | mk s n lo hi =>
    simp only [stretch,compressed,Group.mk.injEq,and_true,true_and]
    exact Nat.mul_div_cancel' align

theorem projection_step (d : ℕ) {l : ℕ} (lbound : l≤bound d) {g : Group} (align : 4∣g.score) (t : Table) :
    step Grid.Q (bound d-l) (compressed g) (projection l t)=projection l (step Grid.Q (top d) g t) := by
  have h := stride_step Grid.Q (top d) (by decide : 0<4) (compressed g) t
  rw [unstretch g align,show top d/4=bound d by unfold top bound First.top First.shortTop;omega] at h
  exact (step_slice Grid.Q (bound d) (compressed g) (strideTable 4 t) lbound).trans
    (congrArg (fun tab=>slice tab l) h)

theorem stages_agree (d : ℕ) {l : ℕ} (lbound : l≤bound d) (gs : List Group)
    (ok : ∀g∈gs,0<g.score ∧ 4∣g.score) {t : Table} {w out : Pair}
    (known : Agrees words (bound d-l) (projection l t) w)
    (checked : stages (bound d-l) gs w=some out) :
    Agrees words (bound d-l) (projection l (gs.foldl (fun tab g=>step Grid.Q (top d) g tab) t)) out := by
  induction gs generalizing t w with
  | nil => change some w=some out at checked; cases checked;exact known
  | cons g gs ih =>
    have hp := ok g (List.mem_cons_self ..)
    have positive : 0<(compressed g).score := by
      have z := Nat.mul_div_cancel' hp.2;change 0<g.score/4;omega
    change (stage words (bound d-l) (compressed g) w >>= fun v=>stages (bound d-l) gs v)=some out at checked
    obtain ⟨mid,hit,next⟩ := Option.bind_eq_some_iff.mp checked
    have ready := @stage_agrees words words_correct (bound d-l) (compressed g) positive (projection l t) w mid known hit
    have e := projection_step d (g:=g) lbound hp.2 t
    have r := Eq.mp (congrArg (fun s=>Agrees words (bound d-l) s mid) e) ready
    have tailOK (b : Group) (hb : b∈gs) := ok b (List.mem_cons_of_mem g hb)
    simp only [List.foldl_cons]
    exact @ih tailOK (step Grid.Q (top d) g t) mid r next

theorem head_agrees (d : ℕ) {t : Table} {w : Pair} (ag : Agrees words (bound d) (strideTable 4 t) w)
    {l : ℕ} (lbound : l≤bound d) :
    Agrees words (bound d-l) (projection l t) ⟨SimdWords.drop w.a l,SimdWords.drop w.b l⟩ := by
  intro k hk
  have h := ag (l+k) (by omega)
  simpa only [projection,slice,wordTable,words,SimdWords.digit_drop] using h

theorem hard_final (d : ℕ) {w : Pair} (trace : hardAdvance d 0 576 (startWords d)=some w) :
    Agrees words (bound d) (strideTable 4 (hardTable d)) w := by
  have same : hardSegment 0 576=hard := by simp only [First.hardSegment,First.hard,Nat.zero_add]
  change stages (bound d) ((hardSegment 0 576).map Descriptor.group) (startWords d)=some w at trace
  rw [same] at trace
  have ok (g : Group) (hg : g∈hard.map Descriptor.group) : 0<g.score ∧ 4∣g.score := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hg
    change p∈(List.range 576).map (fun j=>cell (256+4*j) (260+4*j)) at hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    change 0<260+4*i ∧ 4∣260+4*i;omega
  have proj (s : Table) : projection 0 s=strideTable 4 s := by
    simp [First.projection,slice,strideTable]
  have init := Eq.mpr (congrArg (fun s=>Agrees words (bound d) s (startWords d)) (proj (seed d))) (seed_agrees d)
  have t := stages_agree d (l:=0) (Nat.zero_le _) (hard.map Descriptor.group) ok init trace
  rw [proj,List.foldl_map] at t
  exact t

end LegendreP2.Greaves.SoftRows
