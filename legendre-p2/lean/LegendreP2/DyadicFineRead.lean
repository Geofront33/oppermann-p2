module

public import LegendreP2.DyadicFineRun
public import LegendreP2.DyadicBlockRefundRun
public import LegendreP2.DyadicBlockFirstMark

@[expose] public section

namespace LegendreP2.DyadicBlockMachine.Fine
open Finset BlockSieve
open FiniteSieve.SimdWords (digit radix)

def projected (w : Pair) (b : Bool) (s : ℕ) := digit (lane w b) (4*s)

private theorem pack_exists (f : ℕ→ℕ) (bound : ∀i,f i<radix) (a K : ℕ) : ∃w,pack f a K=some w := by
  induction K generalizing a with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    obtain ⟨u,eq⟩:=ih (a+1)
    exact ⟨f a + radix*u, by simp [pack,eq,bound]⟩

theorem project {n : ℕ} {P : Finset ℕ} {w : Pair} (full : Word 16 n 4241 P w) :
    ∃q : Pair,TrueWord n P 1061 q ∧ Matches 1061 (projected w) q := by
  obtain ⟨p,hp⟩:=pack_exists (projected w true) (fun i=>FiniteSieve.SimdWords.digit_lt ..) 0 1061
  obtain ⟨m,hm⟩:=pack_exists (projected w false) (fun i=>FiniteSieve.SimdWords.digit_lt ..) 0 1061
  have matchQ : Matches 1061 (projected w) (p,m) := by
    intro b i hi
    cases b
    · simpa [lane] using pack_get hm i hi
    · simpa [lane] using pack_get hp i hi
  refine ⟨(p,m),?_,matchQ⟩
  intro d s hd sc live
  have bound : d^16≤2^(4*s) := by
    rw [Nat.mul_comm 4 s,pow_mul,show d^16=(d^4)^4 by rw [←pow_mul]]
    exact Nat.pow_le_pow_left sc.2 4
  rw [matchQ _ _ live,matchQ _ _ live]
  exact full d _ hd bound (by omega)

def fineRowFee (v : ℕ) (w : Pair) := ∑t∈Ioc v (1060-v),boxFee v t (projected w false (v+t))

theorem sampled_row {n v : ℕ} {w : Pair} (theta : DyadicPrimeMass.Theta4) (hn : 0<n) (gt : 212<v)
    (full : Word 16 n 4241 (prefixPrimes v) w) :
    (fineRowFee v w:ℝ)*1027*firstScale n≤S*rowMass n v := by
  obtain ⟨q,state,matchQ⟩:=project full
  have e : fineRowFee v w=rowFee v q := by
    apply sum_congr rfl;intro t ht
    exact congrArg (boxFee v t) ((matchQ false _ (by
      obtain ⟨l,r⟩:=mem_Ioc.mp ht;omega)).symm)
  rw [e]
  exact row_fee_physical theta hn gt state

def readMarks (Y lo hi : ℕ) (w : Pair) := ∑v∈Ioc lo hi,markFee Y v (projected w true v)

theorem sampled_marks {n z Y lo hi : ℕ} {w : Pair} (theta : DyadicPrimeMass.Theta4) (hn : 0<n)
    (cut : 26≤69*lo/400) (ord : lo≤hi) (upper : hi≤Y) (live : hi<1061)
    (full : Word 16 n 4241 (prefixPrimes z) w) :
    (S:ℝ)*markRange n z Y lo hi≤(readMarks Y lo hi w:ℝ)*(n*V (prefixPrimes z)) := by
  obtain ⟨q,state,matchQ⟩:=project full
  have e : readMarks Y lo hi w=sharpFee Y lo hi q := by
    apply sum_congr rfl;intro v hv
    exact congrArg (markFee Y v) ((matchQ true _ ((mem_Ioc.mp hv).2.trans_lt live)).symm)
  rw [e]
  exact sharp_range theta hn cut ord upper live state

def watch (lo : ℕ) (start : Record) : ℕ→Option Record
  | 0=>some start
  | j+1=> do
    let (p,paid)←watch lo start j
    let v:=lo+j+1
    let w←run 4241 (4*(lo+j)) p 4
    return (w,paid+fineRowFee v w)

theorem watch_join {lo a b : ℕ} {x y z : Record} (first : watch lo x a=some y)
    (last : watch (lo+a) y b=some z) : watch lo x (a+b)=some z := by
  induction b generalizing z with
  | zero=>obtain rfl:=Option.some.inj last;simpa using first
  | succ b ih =>
    simp only [watch,bind,Option.bind_eq_some_iff] at last ⊢
    obtain ⟨p,previous,post⟩:=last
    exact ⟨p,ih previous,by simpa [Nat.add_assoc] using post⟩

theorem watch_sound {C : ℝ} (d : Cutpoints.Dusart56 C) (theta : DyadicPrimeMass.Theta4) {n j : ℕ}
    {start out : Record} (hn : 0<n) (old : Word 16 n 4241 (prefixPrimes 212) start.1)
    (zero : start.2=0) (eq : watch 212 start j=some out) :
    Word 16 n 4241 (prefixPrimes (212+j)) out.1 ∧
    (out.2:ℝ)*1027*firstScale n ≤ (S:ℝ)*∑v∈Ioc 212 (212+j),rowMass n v := by
  induction j generalizing out with
  | zero=>obtain rfl:=Option.some.inj eq;simpa [zero] using old
  | succ j ih =>
    simp only [watch,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at eq
    obtain ⟨⟨w,fee⟩,prior,newWord,hs,rfl⟩:=eq
    obtain ⟨state,paid⟩:=ih prior
    have pp : primesAt (4*(212+j))=prefixPrimes (212+j) := by rw [high_prefix (by omega)];congr 1;omega
    have ss : primesAt (4*(212+j)+4)=prefixPrimes (212+(j+1)) := by rw [high_prefix (by omega)];congr 1;omega
    rw [←pp] at state
    have next:=run_sound d hn state hs
    rw [ss] at next
    have feeB:=sampled_row theta hn (by omega : 212<212+(j+1)) next
    refine ⟨next,?_⟩
    rw [show 212+(j+1)=(212+j)+1 by omega,sum_Ioc_succ_top (by omega : 212≤212+j),mul_add]
    simpa only [Nat.cast_add,add_mul,Nat.add_assoc] using add_le_add paid feeB

end LegendreP2.DyadicBlockMachine.Fine
