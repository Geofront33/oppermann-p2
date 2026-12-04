module

public import LegendreP2.NestedTotalError
public import LegendreP2.NestedChoiceDefs

@[expose] public section

namespace LegendreP2.NestedSupportCount

noncomputable section
open Finset NestedAssembly NestedWeights
open scoped Classical BigOperators

set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

/-- Actual descending lists attached to a sequence of chosen subsets of
score buckets. Each block is sorted by its prime values. -/
def lists : ℕ → Bool → ℕ → Finset (List ℕ)
  | 0,_,_ => {[]}
  | q+1,b,s => (CompletePrimes.bucket (q+1)).powerset.biUnion fun T =>
      if room b s (q+1) T.card then (lists q (next b T.card) (s+T.card*(q+1))).image
        (fun zs => T.sort (· ≥ ·) ++ zs) else ∅

theorem lists_card (q : ℕ) (b : Bool) (s : ℕ) : (lists q b s).card ≤ choices q b s := by
  induction q generalizing s b with
  | zero => simp [lists,choices]
  | succ q ih =>
    rw [lists,choices]
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro T _
    split_ifs with r
    · exact card_image_le.trans (ih ..)
    · simp

theorem next_succ (b : Bool) (j : ℕ) : next b (j+1)=next (!b) j := by
  by_cases h : j%2=0
  · have odd : (j+1)%2≠0 := by omega
    simp [next,h,odd]
  · have even : (j+1)%2=0 := by omega
    simp [next,h,even]

private theorem suffix_ok (pre rs : List ℕ) (q s : ℕ) (b : Bool)
    (scoreEq : ∀ p ∈ pre, score p=q) (ok : accepted smallNext smallTest s b (pre++rs)) :
    accepted smallNext smallTest (s+pre.length*q) (next b pre.length) rs := by
  induction pre generalizing s b with
  | nil => simpa [next] using ok
  | cons p pre ih =>
    have tail := ih (smallNext s p) (!b) (fun p hp => scoreEq p (List.mem_cons_of_mem _ hp)) ok.2
    have sp := scoreEq p List.mem_cons_self
    simpa only [smallNext,sp,List.length_cons,Nat.add_mul,one_mul,next_succ,
      Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using tail

private theorem last_test (pre rs : List ℕ) (q s : ℕ) (b : Bool)
    (nonempty : pre≠[]) (scoreEq : ∀ p ∈ pre, score p=q)
    (ok : accepted smallNext smallTest s b (pre++rs)) (tested : next b pre.length=false) :
    s+pre.length*q+q<433 := by
  induction pre generalizing s b with
  | nil => exact (nonempty rfl).elim
  | cons p pre ih =>
    have sp := scoreEq p List.mem_cons_self
    by_cases h : pre=[]
    · subst pre
      have hb : b=true := by cases b <;> simp_all [next]
      have hh := ok.1 hb
      simp only [smallTest,sp] at hh
      simp only [List.length_cons,List.length_nil,zero_add,one_mul]
      omega
    · have hh := ih (smallNext s p) (!b) h (fun p hp => scoreEq p (List.mem_cons_of_mem _ hp)) ok.2
        (by simpa only [List.length_cons,next_succ] using tested)
      simpa only [List.length_cons,Nat.add_mul,one_mul,smallNext,sp,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh

private theorem fixed_sum {pre : List ℕ} {q : ℕ} (scoreEq : ∀ p ∈ pre, score p=q) :
    (pre.map score).sum=pre.length*q := by
  induction pre with
  | nil => simp
  | cons p pre ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul,
      scoreEq p List.mem_cons_self,ih (fun z h => scoreEq z (List.mem_cons_of_mem _ h)),Nat.add_comm]

private theorem score_mono : Monotone score := fun _ _ h =>
  Nat.size_le_size (Nat.sub_le_sub_right (Nat.pow_le_pow_left h 4) 1)

private theorem split_score (q : ℕ) (xs : List ℕ) (ord : xs.Pairwise (· > ·))
    (cap : ∀ p ∈ xs, score p≤q+1) :
    ∃ pre rs, xs=pre++rs ∧ (∀ p ∈ pre, score p=q+1) ∧ (∀ p ∈ rs, score p≤q) := by
  induction xs with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons p xs ih =>
    obtain ⟨heads,tail⟩ := List.pairwise_cons.mp ord
    by_cases eq : score p=q+1
    · obtain ⟨pre,rs,split,uniform,rest⟩ := ih tail (fun r h => cap r (List.mem_cons_of_mem _ h))
      exact ⟨p::pre,rs,by simp [split],by simpa [eq] using uniform,rest⟩
    · have small : score p≤q := by have h:=cap p List.mem_cons_self; omega
      exact ⟨[],p::xs,rfl,by simp,fun r h => by
        rcases List.mem_cons.mp h with rfl | h
        · exact small
        · exact (score_mono (heads r h).le).trans small⟩

/-- Every accepted list embeds into the actual sets counted by the DP. The
global 433 cap is used only for the unchecked last member of a block. -/
theorem mem_lists (q : ℕ) (b : Bool) (s : ℕ) (xs : List ℕ)
    (ord : xs.Pairwise (· > ·)) (bounds : ∀ p ∈ xs, 0<score p ∧ score p≤q)
    (pr : ∀ p ∈ xs, p.Prime ∧ (p:ℝ)<Real.exp 15)
    (total : s+(xs.map score).sum<433) (ok : accepted smallNext smallTest s b xs) :
    xs ∈ lists q b s := by
  induction q generalizing b s xs with
  | zero =>
    cases xs with
    | nil => simp [lists]
    | cons x xs => have bad := bounds x List.mem_cons_self; omega
  | succ q ih =>
    have pieces := split_score q xs ord (fun p h => (bounds p h).2)
    let pre := pieces.choose
    let rs := pieces.choose_spec.choose
    have split : xs=pre++rs := pieces.choose_spec.choose_spec.1
    have uniform : ∀ p ∈ pre, score p=q+1 := pieces.choose_spec.choose_spec.2.1
    have rest : ∀ p ∈ rs, score p≤q := pieces.choose_spec.choose_spec.2.2
    rw [split] at ord bounds pr total ok ⊢
    have ⟨oPre,oRs,oCross⟩ := List.pairwise_append.mp ord
    let T := pre.toFinset
    have hT : T ∈ (CompletePrimes.bucket (q+1)).powerset := by
      apply mem_powerset.mpr
      intro p hp
      have pm := List.mem_toFinset.mp hp
      obtain ⟨a,c⟩ := pr p (List.mem_append_left _ pm)
      exact (CompletePrimes.bucket_spec ..).mpr ⟨a,c,uniform p pm⟩
    have hc : T.card=pre.length := List.toFinset_card_of_nodup oPre.nodup
    have sorted : T.sort (· ≥ ·)=pre := (List.toFinset_sort _ oPre.nodup).mpr (oPre.imp fun h => h.le)
    rw [List.map_append,List.sum_append,fixed_sum uniform] at total
    have hr : room b s (q+1) T.card := by
      unfold room
      rw [hc]
      split_ifs with no
      · omega
      · have ne : pre≠[] := fun h => no (Or.inl (by simp [h]))
        have flag : next b pre.length=false := by
          cases he : next b pre.length <;> simp_all
        exact last_test pre rs (q+1) s b ne uniform ok flag
    rw [lists,mem_biUnion]
    refine ⟨T,hT,?_⟩
    rw [if_pos hr,mem_image]
    refine ⟨rs,?_,by rw [sorted]⟩
    rw [hc]
    exact ih _ _ _ oRs (fun p h => ⟨(bounds p (List.mem_append_right _ h)).1,rest p h⟩)
      (fun p h => pr p (List.mem_append_right _ h)) (by omega) (suffix_ok pre rs _ _ _ uniform ok)

attribute [local irreducible] lists choices

theorem actual_subset (n : ℕ) (b : Bool) : smallSupport n b ⊆ lists 87 b 0 := by
  intro xs hx
  change xs ∈ (NestedDivisors.terms (small n)).filter _ at hx
  have membership := mem_filter.mp hx
  have hs := membership.1
  have ok := membership.2
  have sub : xs.Sublist (small n) := List.mem_sublists'.mp (List.mem_toFinset.mp hs)
  have o : (small n).Pairwise (· ≥ ·) := Finset.pairwise_sort ..
  have ne : (small n).Pairwise (· ≠ ·) := Finset.sort_nodup ..
  have ord : xs.Pairwise (· > ·) := ((o.and ne).imp (fun ⟨c,d⟩ => lt_of_le_of_ne c d.symm)).sublist sub
  have pr p (h : p∈xs) : p.Prime ∧ (p:ℝ)<Real.exp 15 := by
    obtain ⟨hm,lt⟩ := mem_filter.mp ((Finset.mem_sort ..).mp (sub.subset h))
    exact ⟨(Nat.mem_primesBelow.mp hm).2,lt⟩
  have bounds p (h : p∈xs) : 0<score p ∧ score p≤87 := by
    obtain ⟨pp,small⟩ := pr p h
    have top : p<3269018 := by exact_mod_cast small.trans CompletePrimes.exp15_endpoint.2
    have high := Nat.pow_le_pow_left top.le 4
    have low := Nat.pow_le_pow_left pp.two_le 4
    unfold score
    refine ⟨Nat.lt_size.mpr (by norm_num at low ⊢; omega),Nat.size_le.mpr ?_⟩
    exact (Nat.sub_le ..).trans_lt (high.trans_lt (by decide +kernel))
  have forward := small_support (o.sublist sub) (S:=0) (by decide) (fun p qs h _ => by
    have hh := (bounds p (by simp [h])).2
    omega) ok
  exact mem_lists 87 b 0 xs ord bounds pr forward ok

theorem actual_count (n : ℕ) (b : Bool) : (smallSupport n b).card ≤ choices 87 b 0 :=
  (card_le_card (actual_subset n b)).trans (lists_card ..)

private theorem room_peel (b : Bool) (s q j : ℕ) (h : room b s q (j+1)) :
    (b=true → s+2*q<433) ∧ room (!b) (s+q) q j := by
  cases j with
  | zero =>
    cases b <;> simp_all [room,next]
    all_goals omega
  | succ t =>
    have f := next_succ b (t+1)
    simp only [room,Nat.succ_ne_zero,false_or,Nat.add_mul,one_mul,f] at *
    split_ifs at * <;> constructor <;> intros <;> omega

private theorem block_ok (pre rs : List ℕ) (q s : ℕ) (b : Bool)
    (uni : ∀ p ∈ pre, score p=q) (h : room b s q pre.length)
    (tail : accepted smallNext smallTest (s+pre.length*q) (next b pre.length) rs) :
    accepted smallNext smallTest s b (pre++rs) := by
  induction pre generalizing s b with
  | nil => simpa [next] using tail
  | cons p pre ih =>
    have sp := uni p List.mem_cons_self
    obtain ⟨head,rest⟩ := room_peel b s q pre.length h
    constructor
    · simpa only [smallTest,sp] using head
    · rw [smallNext,sp]
      apply ih _ _ (fun z hz => uni z (List.mem_cons_of_mem _ hz)) rest
      simpa only [List.length_cons,Nat.add_mul,one_mul,next_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using tail

/-- Every sequence emitted by the score blocks retains the precise Rosser
acceptance condition and consists of distinct primes in descending order. -/
theorem lists_sound (q : ℕ) (b : Bool) (s : ℕ) (xs : List ℕ) (mem : xs∈lists q b s) :
    xs.Pairwise (· > ·) ∧ (∀ p ∈ xs, score p≤q ∧ p.Prime ∧ (p:ℝ)<Real.exp 15) ∧
      accepted smallNext smallTest s b xs := by
  induction q generalizing b s xs with
  | zero =>
    rw [lists,mem_singleton] at mem
    subst xs; simp [accepted]
  | succ q ih =>
    rw [lists,mem_biUnion] at mem
    obtain ⟨T,ht,hm⟩ := mem
    split_ifs at hm with roomT
    · obtain ⟨rs,hrs,rfl⟩ := mem_image.mp hm
      obtain ⟨os,ps,oks⟩ := ih _ _ _ hrs
      let pre := T.sort (· ≥ ·)
      have item p (h : p ∈ pre) := (CompletePrimes.bucket_spec _ _).mp ((mem_powerset.mp ht) ((mem_sort ..).mp h))
      have uni : ∀ p∈pre, score p=q+1 := fun p h => (item p h).2.2
      have len : pre.length=T.card := length_sort ..
      refine ⟨List.pairwise_append.mpr ⟨(Finset.sortedGT_sort _).pairwise,os,?_⟩,?_,?_⟩
      · intro p hp r hr
        apply lt_of_not_ge
        intro h
        have a := score_mono h
        have c := uni p hp
        have d := (ps r hr).1
        omega
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · have v := item p hp
          exact ⟨(uni p hp).le,v.1,v.2.1⟩
        · exact ⟨(ps p hp).1.trans (Nat.le_succ _),(ps p hp).2⟩
      · exact block_ok pre _ _ _ _ uni (len.symm ▸ roomT) (by rwa [len])
    · exact False.elim (notMem_empty _ hm)

/-- At the cutoff of the infinite interval, the block lists coincide with
all the actually accepted prime divisors, preserving every multiplicative weight. -/
theorem actual_eq {n : ℕ} (hl : 8900≤NestedConclusion.L n) (b : Bool) :
    smallSupport n b=lists 87 b 0 := by
  apply Finset.Subset.antisymm (actual_subset n b)
  intro xs hx
  have ⟨ord,items,ok⟩ := lists_sound 87 b 0 xs hx
  apply mem_filter.mpr
  refine ⟨List.mem_toFinset.mpr (List.mem_sublists'.mpr ?_),ok⟩
  apply List.sublist_of_subperm_of_pairwise (r:=(· ≥ ·)) _ (ord.imp fun h => h.le) (Finset.pairwise_sort ..)
  apply List.subperm_of_subset ord.nodup
  intro p hp
  have item := (items p hp).2
  have z : Real.exp 15 ≤ NestedConclusion.z n := Real.exp_le_exp.mpr (by norm_num [NestedModel.u]; linarith)
  apply (Finset.mem_sort ..).mpr
  exact mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr (item.2.trans_le z),item.1⟩,item.2⟩

end
end LegendreP2.NestedSupportCount
