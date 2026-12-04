module

public import LegendreP2.GreavesWheelMotion

@[expose] public section

namespace LegendreP2.Greaves.Wheel
open Finset
open FiniteSieve.SimdWords
set_option maxHeartbeats 600000

structure Wave where
  value : ℕ
  slope : ℕ
  deriving Inhabited

def segment (bits k len : ℕ) := FiniteSieve.SimdWords.mix len (drop bits k) 0

private theorem segment_at (bits k len i : ℕ) (hi : i<len) :
    digit (segment bits k len) i=digit bits (k+i) := by
  simp [segment,mix_get,hi,digit_drop]

def Wave.trueAt (P : Finset ℤ) (len a : ℕ) (w : Wave) : Prop :=
  ∀i<len,digit w.value i=height P i a ∧ digit w.slope i=population P i a

def initial (bits origin len : ℕ) : Wave := ⟨0,segment bits origin len⟩

theorem initial_spec (P : Finset ℤ) (len origin : ℕ) {bits : ℕ}
    (hbits : ∀i, digit bits i=hit P (-(origin:ℤ)+i)) :
    Wave.trueAt P len 0 (initial bits origin len) := by
  intro i hi
  simp only [initial,height_zero,population_zero,segment_at _ _ _ _ hi,hbits,Nat.cast_add,
    neg_add_cancel_left,FiniteSieve.SimdWords.digit_div,Nat.zero_div,Nat.zero_mod, true_and]

private theorem pop_le (P : Finset ℤ) (c : ℤ) (a : ℕ) : population P c a≤P.card := by
  apply (sum_le_sum (g:=fun _=>1) (s:=P) (fun k _=>show (if |c-2*k|≤(a:ℤ) then (1:ℕ) else 0)≤1 by split <;> decide)).trans
  simp

private theorem height_le (P : Finset ℤ) (c : ℤ) (a : ℕ) : height P c a≤a*P.card := by
  induction a with
  | zero => simp [height_zero]
  | succ a ih => rw [height_succ,Nat.succ_mul]; exact Nat.add_le_add ih (pop_le ..)

def nextWave (bits origin len a : ℕ) (w : Wave) : Wave :=
  ⟨w.value+w.slope,w.slope+segment bits (origin-(a+1)) len+segment bits (origin+(a+1)) len⟩

theorem next_spec (P : Finset ℤ) {bits origin len a : ℕ} {w : Wave}
    (ha : a+1≤origin) (hbits : ∀i, digit bits i=hit P (-(origin:ℤ)+i))
    (space : (origin+2)*(P.card+2)<radix) (known : Wave.trueAt P len a w) :
    Wave.trueAt P len (a+1) (nextWave bits origin len a w) := by
  have small : (a+1)*P.card<radix :=
    lt_of_le_of_lt (Nat.mul_le_mul (by omega : a+1≤origin+2) (by omega : P.card≤P.card+2)) space
  have bins : P.card+2<radix := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega : 0<origin+2)) space
  have pops (i : ℕ) (hi : i<len) := (known i hi).2
  have minus (i : ℕ) (hi : i<len) :
      digit (segment bits (origin-(a+1)) len) i=hit P ((i:ℤ)-(a+1)) := by
    rw [segment_at _ _ _ _ hi,hbits];congr 1;omega
  have plus (i : ℕ) (hi : i<len) :
      digit (segment bits (origin+(a+1)) len) i=hit P ((i:ℤ)+(a+1)) := by
    rw [segment_at _ _ _ _ hi,hbits];congr 1;omega
  have slope1 (i : ℕ) (hi : i<len) :
      digit (w.slope+segment bits (origin-(a+1)) len) i=population P i a+hit P ((i:ℤ)-(a+1)) := by
    rw [digit_add,pops i hi,minus i hi]
    intro j hj
    rw [pops j (by omega),minus j (by omega)]
    have u:=pop_le P j a;have v:=hit_le P ((j:ℤ)-(a+1));omega
  intro i hi
  constructor
  · change digit (w.value+w.slope) i=_
    rw [digit_add,(known i hi).1,pops i hi,height_succ]
    intro j hj
    rw [(known j (by omega)).1,pops j (by omega)]
    have ht:=height_le P j a;have b:=pop_le P j a
    rw [Nat.succ_mul] at small;omega
  · change digit (w.slope+segment bits _ len+segment bits _ len) i=_
    rw [digit_add,slope1 i hi,plus i hi,population_succ]
    intro j hj
    rw [slope1 j (by omega),plus j (by omega)]
    have p:=pop_le P j a
    have m:=hit_le P ((j:ℤ)-(a+1));have s:=hit_le P ((j:ℤ)+(a+1));omega

def between (len lo hi x : ℕ) :=
  (checkedSub len x (splat len lo)).isSome && (checkedSub len (splat len hi) x).isSome

theorem between_spec {len lo hi x : ℕ} (small : lo<radix ∧ hi<radix)
    (test : between len lo hi x=true) {i : ℕ} (inside : i<len) : lo≤digit x i ∧ digit x i≤hi := by
  simp only [between,Bool.and_eq_true] at test
  obtain ⟨l,h⟩:=test
  obtain ⟨w,l⟩:=Option.isSome_iff_exists.mp l
  obtain ⟨v,h⟩:=Option.isSome_iff_exists.mp h
  have a:=(checkedSub_get l i).1
  have b:=(checkedSub_get h i).1
  simpa only [digit_splat _ _ _ small.1,digit_splat _ _ _ small.2,if_pos inside] using And.intro a b

def waveRun (bits origin len : ℕ) (low high : ℕ→ℕ) (a : ℕ) : ℕ→Wave→Option Wave
  | 0,w=>some w
  | n+1,w=>do
    let w'←waveRun bits origin len low high a n w
    let v:=nextWave bits origin len (a+n) w'
    if between len (low (a+n+1)) (high (a+n+1)) v.value then return v else none

theorem join_wave {bits origin len : ℕ} {low high : ℕ→ℕ} {a n m : ℕ} {u v w : Wave}
    (p : waveRun bits origin len low high a n u=some v) (q : waveRun bits origin len low high (a+n) m v=some w) :
    waveRun bits origin len low high a (n+m) u=some w := by
  induction m generalizing w with
  | zero => change some v=some w at q;cases q;exact p
  | succ m ih =>
    rw [waveRun] at q
    obtain ⟨s,hs,next⟩:=Option.bind_eq_some_iff.mp q
    change (waveRun bits origin len low high a (n+m) u >>= _)=some w
    rw [ih hs]
    change (if between len (low (a+(n+m)+1)) (high (a+(n+m)+1))
      (nextWave bits origin len (a+(n+m)) s).value then some (nextWave bits origin len (a+(n+m)) s) else none)=some w
    rw [←Nat.add_assoc a n m]
    exact next

theorem checked_radii (P : Finset ℤ) {bits origin len a n : ℕ} {u v : Wave} {lo hi : ℕ→ℕ}
    (hbits : ∀i, digit bits i=hit P (-(origin:ℤ)+i)) (space : (origin+2)*(P.card+2)<radix)
    (cap : a+n≤origin) (sizes : ∀j≤origin,lo j<radix ∧ hi j<radix)
    (initialState : Wave.trueAt P len a u) (h : waveRun bits origin len lo hi a n u=some v) :
    Wave.trueAt P len (a+n) v ∧ ∀ r : ℕ, a < r → r ≤ a+n → ∀ i : ℕ, i < len → lo r ≤ height P i r ∧ height P i r ≤ hi r := by
  induction n generalizing v with
  | zero => change some u=some v at h;cases h;exact ⟨initialState,by omega⟩
  | succ n ih =>
    rw [waveRun] at h
    obtain ⟨w,prev,endState⟩:=Option.bind_eq_some_iff.mp h
    let d:=nextWave bits origin len (a+n) w
    change (if between len (lo (a+n+1)) (hi (a+n+1)) d.value then some d else none)=some v at endState
    have test : between len (lo (a+n+1)) (hi (a+n+1)) d.value=true := by
      split at endState <;> simp_all
    have eq : d=v := by simpa only [test,if_true,Option.some.injEq] using endState
    obtain ⟨wave,covered⟩:=ih (by omega) prev
    have live:=next_spec P (by omega : a+n+1≤origin) hbits space wave
    subst v
    refine ⟨live,?_⟩
    intro r ar top i ii
    by_cases prior : r≤a+n
    · exact covered r ar prior i ii
    have e : r=a+n+1 := by omega
    subst r
    rw [←(live i ii).1]
    exact between_spec (sizes _ (by omega)) test ii

end LegendreP2.Greaves.Wheel
