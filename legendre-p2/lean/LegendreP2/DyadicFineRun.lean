module

public import LegendreP2.DyadicFineSeed
public import LegendreP2.DyadicFineMass

@[expose] public section

namespace LegendreP2.DyadicBlockMachine.Fine
open Finset BlockSieve FiniteSieve
open SimdWords (digit)
set_option maxRecDepth 12000
set_option exponentiation.threshold 1000000

def primesAt (v : ℕ) := if v≤352 then smallPrefix v else prefixPrimes (v/4)

theorem high_prefix {v : ℕ} (h : 352≤v) : primesAt v=prefixPrimes (v/4) := by
  rcases eq_or_lt_of_le h with rfl|gt
  · exact quarter_eq 88
  · simp [primesAt,not_le.mpr gt]

def stageAt (K v : ℕ) (w : Pair) : Option Pair :=
  if v≤352 then
    if smallSize v=0 then some w else
    if smallMass v<S then blockStage K (smallMass v) (some (smallSize v)) v w else none
  else if v%4=0 then
    if wideMass (v/4)<S then blockStage K (wideMass (v/4)) none v w else none
  else some w

theorem stage_sound {C : ℝ} (d : Cutpoints.Dusart56 C) {n K v : ℕ} {w r : Pair} (hn : 0<n) (hv : 1≤v)
    (old : Word 16 n K (primesAt (v-1)) w) (run : stageAt K v w=some r) : Word 16 n K (primesAt v) r := by
  by_cases low : v≤352
  · have prev : v-1≤352 := by omega
    simp only [primesAt,if_pos prev] at old
    simp only [primesAt,if_pos low]
    have join : smallPrefix (v-1) ∪ smallBlock v=smallPrefix v := by
      apply Finset.union_sdiff_of_subset
      intro p h;obtain ⟨pr,l⟩:=mem_smallPrefix.mp h
      exact mem_smallPrefix.mpr ⟨pr,l.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))⟩
    by_cases empty : smallSize v=0
    · have count := congrArg Prod.fst (actual_fineTally hv low)
      have b0 : smallBlock v=∅ := card_eq_zero.mp ((show smallSize v=(smallBlock v).card from count).symm.trans empty)
      obtain rfl : w=r := by simpa [stageAt,low,empty] using run
      simpa only [←join,b0,union_empty] using old
    · by_cases fits : smallMass v<S
      · simp only [stageAt,if_pos low,if_neg empty,if_pos fits] at run
        rw [←join]
        exact step hn disjoint_sdiff (fun p hp=>(mem_smallPrefix.mp hp).1)
          (fun p hp=>(mem_smallBlock.mp hp).1) (fun p hp=>(mem_smallBlock.mp hp).2.2.le)
          (small_sound hv low fits) old run
      · simp [stageAt,low,empty,fits] at run
  · rw [high_prefix (by omega : 352≤v-1)] at old
    rw [high_prefix (by omega)]
    by_cases gate : v%4=0
    · let a:=v/4
      have big : 88<a := by dsimp [a];omega
      have near : (v-1)/4=a-1 := by dsimp [a];omega
      rw [near] at old
      by_cases fits : wideMass a<S
      · simp only [stageAt,if_neg low,if_pos gate,show wideMass (v/4)<S from fits,if_true] at run
        change Word 16 n K (prefixPrimes a) r
        rw [←join_block a]
        apply step hn (disjoint_block a) (fun p hp=>(mem_prefix.mp hp).1) (fun p hp=>(mem_block.mp hp).1)
          _ (wide_sound d big fits) old run
        intro p hp
        have four : v=a*4 := by dsimp [a];omega
        rw [four,pow_mul,show p^16=(p^4)^4 by rw [←pow_mul]]
        exact Nat.pow_le_pow_left (mem_block.mp hp).2.2.le 4
      · simp [stageAt,low,gate,show ¬wideMass (v/4)<S from fits] at run
    · obtain rfl : w=r := by simpa [stageAt,low,gate] using run
      rwa [show (v-1)/4=v/4 by omega] at old

def run (K lo : ℕ) (w : Pair) : ℕ→Option Pair
  | 0=>some w
  | i+1=>do let last←run K lo w i;stageAt K (lo+i+1) last

theorem run_sound {C : ℝ} (d : Cutpoints.Dusart56 C) {n K lo count : ℕ} {w r : Pair} (hn : 0<n)
    (old : Word 16 n K (primesAt lo) w) (h : run K lo w count=some r) :
    Word 16 n K (primesAt (lo+count)) r := by
  induction count generalizing r with
  | zero => obtain rfl:=Option.some.inj h;simpa using old
  | succ i ih =>
    simp only [run,bind,Option.bind_eq_some_iff] at h
    obtain ⟨p,prior,post⟩:=h
    exact stage_sound d hn (by omega) (by simpa only [show lo+(i+1)-1=lo+i by omega] using ih prior) post

def fineSeed (k K : ℕ) : Option Pair := do
  let a←pack (seedAt k true) 0 K
  let b←pack (seedAt k false) 0 K
  return (a,b)

theorem seed_true {n k K : ℕ} {w : Pair} (len : 2^k≤n) (h : fineSeed k K=some w) : Word 16 n K (primesAt 56) w := by
  simp only [fineSeed,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at h
  obtain ⟨a,ha,b,hb,rfl⟩:=h
  have pp : primesAt 56=prefixPrimes 14 := quarter_eq 14
  rw [pp]
  intro d s hd hs live
  have cn: 0<n := (Nat.two_pow_pos _).trans_le len
  have one:=wheel_accurate cn d (fineD k s) hd (fineD_bound len hs)
  have upper:=pack_get ha s live
  have lower:=pack_get hb s live
  simp only [Nat.zero_add] at lower upper
  change -( (digit b s:ℝ)/S)≤_ ∧ _≤(digit a s:ℝ)/S
  rw [upper,lower]
  exact one

theorem run_join {K lo a b : ℕ} {w m z : Pair} (x : run K lo w a=some m)
    (y : run K (lo+a) m b=some z) : run K lo w (a+b)=some z := by
  induction b generalizing z with
  | zero => obtain rfl:=Option.some.inj y;simpa using x
  | succ b ih =>
    simp only [run,bind,Option.bind_eq_some_iff] at y ⊢
    obtain ⟨p,prev,post⟩:=y
    exact ⟨p,ih prev,by simpa [Nat.add_assoc] using post⟩

end LegendreP2.DyadicBlockMachine.Fine
