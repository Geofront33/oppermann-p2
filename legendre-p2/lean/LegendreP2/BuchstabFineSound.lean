module

public import LegendreP2.BuchstabFineMaster

@[expose] public section

namespace LegendreP2.BuchstabTwoCut.Fine
open Finset FiniteSieve FiniteTriangle Greaves Cutpoints MarkBuckets BlockSieve
noncomputable section

def initial (low : ℕ) := Wheel.Six.seed Grid.Q (fun s=>Grid.upper ((s:ℤ)-(low+127:ℕ)))
def actual (low i : ℕ) := (groups i).foldl (fun t g=>step Grid.Q (low+639) g t) (initial low)

/-- The coordinates of every earlier physical table are a suffix of the
one modulus-six master, including stages certified by analytic prime masses. -/
theorem actual_slice {low : ℕ} (lo : low≤15744) (i : ℕ) :
    actual low i = slice (master i) (15744-low) := by
  let d := 15744-low
  have cells (s : ℕ) : ((d+s:ℕ):ℤ)-(First.start+127:ℕ)=(s:ℤ)-(low+127:ℕ) := by
    dsimp only [d,First.start]; push_cast; omega
  have seed : initial low=slice First.baseTable d := by
    apply congrArg₂ Table.mk <;> funext s <;>
      simp only [initial,slice,First.baseTable,Wheel.Six.seed,cells]
  have shift := fold_slice Grid.Q First.top (groups i) First.baseTable (l:=d) (by dsimp [d,First.top];omega)
  have top : First.top-d=low+639 := by dsimp only [d,First.top];omega
  rw [top,←seed] at shift
  exact shift

private theorem harden {n top a b : ℕ} {g : Group} {t : Table}
    (ab : a≤b) (cert : GroupCertificate Grid.Q top (bucket a b) g 1)
    (old : Sound Grid.Q n top (First.prior a) t) :
    Sound Grid.Q n top (First.prior b) (step Grid.Q top g t) := by
  have result := weighted_step cert (hard_start old) (fun m=>by
    unfold oldWeight; split_ifs
    · exact div_nonneg (mul_nonneg (by norm_num) (le_max_left ..)) (radius_pos n).le
    · rfl) (by norm_num) (le_refl _) (by decide) (fun p hp=>(Nat.mem_primesBelow.mp hp).2) First.bucket_disjoint
  have weights (m : ℕ) :
      oldWeight n (First.prior a) m*softFactor (bucket a b) 1 m =
        oldWeight n (First.prior a ∪ bucket a b) m := by
    have null : ((bucket a b).filter (·∣m)).card=0 ↔ Rough (bucket a b) m := by
      simp [Rough,Finset.filter_eq_empty_iff]
    have union : Rough (First.prior a ∪ bucket a b) m ↔ Rough (First.prior a) m ∧ Rough (bucket a b) m := by
      simp only [Rough,Finset.mem_union]; aesop
    by_cases ha : Rough (First.prior a) m <;> by_cases hb : Rough (bucket a b) m
    all_goals first
      | simp [oldWeight,softFactor,union,ha,hb,null.mpr hb]
      | simp [oldWeight,softFactor,union,ha,hb,mt null.mp hb]
  rw [show (fun m=>oldWeight n (First.prior a) m*softFactor (bucket a b) 1 m)=
    oldWeight n (First.prior a ∪ bucket a b) from funext weights,First.prior_union ab] at result
  exact result

private theorem sweep {n top a w N : ℕ} (f : ℕ→Group) {init : Table}
    (start : Sound Grid.Q n top (First.prior a) init)
    (cert : ∀ j<N,GroupCertificate Grid.Q top (bucket (a+w*j) (a+w*(j+1))) (f j) 1) :
    Sound Grid.Q n top (First.prior (a+w*N))
      (((List.range N).map f).foldl (fun t g=>step Grid.Q top g t) init) := by
  induction N with
  | zero => simpa using start
  | succ N ih =>
    rw [List.range_succ,List.map_append,List.foldl_append]
    exact harden (by rw [Nat.mul_succ];omega) (cert N (by omega)) (ih (fun j hj=>cert j (by omega)))

private theorem short_cell {a b : ℕ} (bp : 0<b) (bb : b≤2816) :
    GroupCertificate Grid.Q top (bucket a b) (First.cell a b).group 1 :=
  First.cell_certificate bp bb

private theorem analytic_cell {a b top : ℕ} {C : ℝ} (hd : Dusart56 C)
    (ap : 2816≤a) (ab : a≤b) (limit : top≤First.top) :
    GroupCertificate Grid.Q top (bucket a b) (Analytic.group Grid.Q First.top a b) 1 := by
  have h := Analytic.certificate (top:=First.top) hd (by decide : 0<Grid.Q) ap ab
  exact ⟨h.score_pos,fun c=>h.full (c.trans limit),h.primes,h.scored,fun j hj=>h.enclosure j (hj.trans limit)⟩

private theorem sweep_bits {C : ℝ} (hd : Dusart56 C) {low n : ℕ}
    (lo : 4096≤low) (hi : low≤15744) (hl : 2^low≤(n+1)^128)
    (i : ℕ) (size : i<23) :
    Sound Grid.Q n (low+639) (First.prior (2432+64*i)) (actual low i) := by
  let a := min (544+16*i) 576
  let b := min (2*(i-2)) 8
  let c := i-6
  let h (j : ℕ) := (First.cell (256+4*j) (260+4*j)).group
  let s (j : ℕ) := (First.cell (2560+32*j) (2592+32*j)).group
  let v (j : ℕ) := Analytic.group Grid.Q First.top (2816+64*j) (2880+64*j)
  have he : First.prior 256=({2,3}:Finset ℕ) := by
    change (cut 256).primesBelow=_
    rw [show cut 256=2^2 from cut_bit 2]
    decide +kernel
  have seed : Sound Grid.Q n (low+639) (First.prior 256) (initial low) := by
    rw [he]; exact Wheel.Six.row_seed_sound lo hl
  have lhs := @sweep n (low+639) 256 4 a h _ seed (by
    intro j hj
    change GroupCertificate _ _ (bucket _ (256+4*(j+1))) (First.cell (256+4*j) (260+4*j)).group _
    rw [show 256+4*(j+1)=260+4*j by omega]
    apply short_cell (by omega)
    dsimp only [a] at hj;omega)
  have group_eq : groups i = (List.range a).map h ++ (List.range b).map s ++ (List.range c).map v := by
    have cb : c≤80 := by dsimp [c];omega
    simp [groups,First.hard,First.narrow,First.broader,a,b,c,h,s,v,←List.map_take,
      List.take_range,List.map_map,Function.comp_def,Nat.min_assoc,Nat.min_eq_left cb]
  unfold actual
  rw [group_eq,List.foldl_append,List.foldl_append]
  by_cases h2 : i<2
  · have b0 : b=0 := by dsimp [b];omega
    have c0 : c=0 := by dsimp [c];omega
    have eq : 256+4*a=2432+64*i := by dsimp [a];omega
    simpa [b0,c0,eq] using lhs
  have hardEnd : 256+4*a=2560 := by dsimp [a];omega
  rw [hardEnd] at lhs
  have mid := @sweep n (low+639) 2560 32 b s _ lhs (by
    intro j hj
    rw [show 2560+32*(j+1)=2592+32*j by omega]
    apply short_cell (by omega)
    dsimp only [b] at hj;omega)
  by_cases h6 : i<6
  · have c0 : c=0 := by dsimp [c];omega
    have eq : 2560+32*b=2432+64*i := by dsimp [b];omega
    simpa [c0,eq] using mid
  have narrowEnd : 2560+32*b=2816 := by dsimp [b];omega
  rw [narrowEnd] at mid
  have endtable := @sweep n (low+639) 2816 64 c v _ mid (by
    intro j _
    rw [show 2816+64*(j+1)=2880+64*j by omega]
    exact analytic_cell hd (by omega) (by omega) (by dsimp [First.top];omega))
  rwa [show 2816+64*c=2432+64*i by dsimp [c];omega] at endtable

theorem actual_sound {C : ℝ} (hd : Dusart56 C) {low n : ℕ}
    (lo : 4096≤low) (hi : low≤15744) (hl : 2^low≤(n+1)^128)
    (i : ℕ) (size : i<23) :
    Sound Grid.Q n (low+639) (cut (2432+64*i)).primesBelow (actual low i) :=
  sweep_bits hd lo hi hl i size

end
end LegendreP2.BuchstabTwoCut.Fine
