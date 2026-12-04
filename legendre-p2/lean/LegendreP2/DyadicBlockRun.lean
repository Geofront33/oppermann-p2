module

public import LegendreP2.DyadicBlockSIMD

@[expose] public section

namespace LegendreP2.DyadicBlockMachine
open BlockSieve FiniteSieve
open SimdWords (splat digit radix)

def TrueWord (n : ℕ) (P : Finset ℕ) (K : ℕ) (w : Pair) : Prop := ∀d s,0<d → Scored d s → s<K →
    -((digit (lane w false) s:ℝ)/S) ≤ T n d P/V P-1 ∧ T n d P/V P-1≤(digit (lane w true) s:ℝ)/S

def extendWord (K U : ℕ) (w : Pair) : Table :=
  fun b s=>if s<K then digit (lane w b) s else if b then U*S else S

private theorem true_extend {n K : ℕ} {P : Finset ℕ} {w : Pair}
    (old : TrueWord n P K w) (prime : ∀p∈P,p.Prime) {U : ℕ} (bound : ∀d>0,T n d P/V P-1≤(U:ℝ)) :
    TrueBounds n P (scaled (extendWord K U w)) := by
  intro d s hd hs
  simp only [scaled,extendWord,Rat.cast_div,Rat.cast_natCast,Bool.false_eq_true,if_false,if_true]
  by_cases inside : s<K
  · simpa [inside] using old d s hd hs inside
  · rw [if_neg inside,if_neg inside,Nat.cast_mul,div_self (by norm_num [S]),mul_div_cancel_right₀ _ (by norm_num [S])]
    refine ⟨?_,bound d hd⟩
    have non : 0≤T n d P := by
      apply mul_nonneg (by positivity); apply Finset.sum_nonneg; intro m hm
      split_ifs
      · exact div_nonneg (le_max_left ..) (Nat.cast_nonneg _)
      · rfl
    linarith only [div_nonneg non (V_pos prime).le]

private theorem stage_true {n h v K m : ℕ} {cap : Option ℕ} {w r : Pair}
    (hn : 0<n) (hx : n^2+2*n≤2^(h+1)) (hv : 15≤v)
    (good : (explicitCoeff m cap).Sound (blockPrimes v))
    (old : TrueWord n (prefixPrimes (v-1)) K w) (run : blockStage K m cap v w=some r) :
    TrueWord n (prefixPrimes v) K r := by
  let P := prefixPrimes (v-1)
  let B := blockPrimes v
  have pr : ∀p∈P,p.Prime := fun p hp=>(mem_prefix.mp hp).1
  have br : ∀p∈B,p.Prime := fun p hp=>(mem_block.mp hp).1
  let U := ⌈((n^2+2*n:ℕ):ℝ)*2/V P⌉₊
  have c (d : ℕ) (hd : 0<d) : T n d P/V P-1≤(U:ℝ) := (universal_upper P pr hn).trans (Nat.le_ceil _)
  let t := extendWord K U w
  have ot : TrueBounds n P (scaled t) := true_extend old pr c
  have legal := stage_legal (t:=t) (fun b i hi=>by simp [t,extendWord,hi]) run
  let V' := ⌈((n^2+2*n:ℕ):ℝ)*2/V (prefixPrimes v)⌉₊
  let after := extendWord K V' r
  have join : P∪B=prefixPrimes v := join_block _
  have onlyPrime : ∀p∈prefixPrimes v,p.Prime := fun p hp=>(mem_prefix.mp hp).1
  have actual := step_checked (n:=n) hv hx (disjoint_block v) pr br
    (fun p hp=>⟨(mem_block.mp hp).2.1,(mem_block.mp hp).2.2.le⟩)
    ot (fun b i=> by dsimp only [scaled]; positivity) good (U:=(V':ℚ)) (next:=scaled after)
    (fun d hd=>by rw [join]; exact (universal_upper _ onlyPrime hn).trans (by rw [Rat.cast_natCast]; exact Nat.le_ceil _))
    (by
      intro b s
      by_cases inside : s<K
      · have lp := legal b s inside
        simp only [after,extendWord,scaled,if_pos inside]
        rcases lp with l|⟨j,par,hj⟩
        · obtain ⟨rfl,fee⟩:=l
          left
          apply (le_div_iff₀ (by norm_num [S] : 0<(S:ℚ))).mpr
          simpa using (Nat.cast_le (α:=ℚ) |>.mpr fee)
        · exact integer_allowed par hj
      · left; cases b <;> simp [after,scaled,extendWord,inside,show (S:ℚ)≠0 by decide])
  rw [join] at actual
  intro d s hd hs hl
  simpa only [scaled,after,extendWord,if_pos hl,Rat.cast_div,Rat.cast_natCast] using actual d s hd hs

def stageAt (K v : ℕ) (w : Pair) : Option Pair :=
  if 15≤v ∧ massNumerator v<S then blockStage K (massNumerator v) (countCap v) v w else none

def iterate (K lo : ℕ) (w : Pair) : ℕ→Option Pair
  | 0 => some w
  | j+1 => do
    let prev ← iterate K lo w j
    stageAt K (lo+j+1) prev

theorem iterate_true {C : ℝ} (hd : Cutpoints.Dusart56 C) {n h K lo steps : ℕ} {w r : Pair}
    (hn : 0<n) (hx : n^2+2*n≤2^(h+1)) (old : TrueWord n (prefixPrimes lo) K w)
    (run : iterate K lo w steps=some r) : TrueWord n (prefixPrimes (lo+steps)) K r := by
  induction steps generalizing r with
  | zero =>
    obtain rfl := Option.some.inj run
    simpa using old
  | succ j ih =>
    simp only [iterate,bind,Option.bind_eq_some_iff] at run
    obtain ⟨p,prev,st⟩:=run
    unfold stageAt at st
    split_ifs at st with good
    · exact stage_true hn hx good.1 (actual_coeff hd good.1 good.2) (by simpa using ih prev) st

def pack (f : ℕ→ℕ) (start : ℕ) : ℕ→Option ℕ
  | 0 => some 0
  | n+1 => do
    let r ← pack f (start+1) n
    if f start<radix then some (f start+radix*r) else none

theorem pack_get {f : ℕ→ℕ} {start K w : ℕ} (run : pack f start K=some w) :
    ∀i,i<K → digit w i=f (start+i) := by
  induction K generalizing start w with
  | zero => omega
  | succ k ih =>
    simp only [pack,bind,Option.bind_eq_some_iff] at run
    obtain ⟨r,rr,h⟩:=run
    split_ifs at h with fit
    · obtain rfl:=Option.some.inj h
      intro i hi
      cases i with
      | zero => simp [SimdWords.digit_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt fit]
      | succ i =>
        rw [SimdWords.digit_succ,Nat.add_mul_div_left _ _ (by decide : 0<radix),Nat.div_eq_of_lt fit,zero_add,
          ih rr i (by omega)]
        congr 1; omega

def seedWord (k K : ℕ) : Option Pair := do
  let a←pack (seedNum k true) 0 K
  let b←pack (seedNum k false) 0 K
  return (a,b)

theorem seedWord_true {n k K : ℕ} {w : Pair} (len : 2^k≤n) (run : seedWord k K=some w) :
    TrueWord n (prefixPrimes 14) K w := by
  simp only [seedWord,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at run
  obtain ⟨a,ha,b,hb,rfl⟩:=run
  intro d s hd hs hK
  have l := pack_get hb s hK
  have r := pack_get ha s hK
  simpa [lane,l,r,Rat.cast_div] using seed_sound len d s hd hs

end LegendreP2.DyadicBlockMachine
