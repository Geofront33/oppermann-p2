module

public import LegendreP2.GreavesFirstHardResult
public import LegendreP2.GreavesFirstPacket

@[expose] public section

namespace LegendreP2.Greaves.SoftRows
open Finset FiniteSieve Simd Cutpoints MarkBuckets
open Packed (Pair)
open First (Descriptor hard compressed stages)
set_option maxRecDepth 100000
set_option maxHeartbeats 500000

def start (d : ℕ) := First.start+4*d
def top (d : ℕ) := First.top+4*d
def bound (d : ℕ) := First.shortTop+d

def seed (d : ℕ) := Wheel.Six.seed Grid.Q fun s=>Grid.upper ((s:ℤ)-(start d+127:ℕ))
def hardTable (d : ℕ) := hard.foldl (fun t p=>step Grid.Q (top d) p.group t) (seed d)

private theorem hardCell {a b upper : ℕ} (b0 : 0<b) (bb : b≤2816) :
    Certifies Grid.Q upper (bucket a b) (First.cell a b).group := by
  have cert := First.cell_certificate (upper:=upper) (a:=a) b0 bb
  refine ⟨cert.score_pos,?_,cert.primes,cert.scored,?_⟩
  · simp [First.cell,Descriptor.group,Bank.numbers_eq bb]
  · intro j hj;simpa using cert.enclosure j hj

theorem hard_sound (d : ℕ) {n : ℕ} (lo : 2^(start d)≤(n+1)^128) :
    Sound Grid.Q n (top d) (2^20).primesBelow (hardTable d) := by
  have init : First.prior 256=({2,3}:Finset ℕ) := by
    have e : edge (256:ℕ)=4 := by norm_num [edge,show (256:ℝ)/128=(2:ℕ) by norm_num,Real.rpow_natCast]
    unfold First.prior;rw [e];norm_num;decide
  have prop (i : ℕ) (hi : i≤576) : Sound Grid.Q n (top d) (First.prior (256+4*i))
      (((List.range i).map fun j=>First.cell (256+4*j) (260+4*j)).foldl
        (fun t p=>step Grid.Q (top d) p.group t) (seed d)) := by
    induction i with
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero,List.range_zero,List.map_nil,List.foldl_nil,init]
      rw [show top d=start d+127+512 by unfold top start First.top First.start;omega]
      exact Wheel.Six.row_seed_sound (e:=start d) (by unfold start First.start;omega) lo
    | succ i ih =>
      rw [List.range_succ,List.map_append,List.foldl_append]
      simp only [List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil]
      have h := step_sound (hardCell (a:=256+4*i) (b:=260+4*i) (by omega) (by omega))
        (ih (by omega)) (by decide) (fun p hp=>(Nat.mem_primesBelow.mp hp).2) First.bucket_disjoint
      rw [First.prior_union (by omega : 256+4*i≤260+4*i)] at h
      convert h using 2 <;> omega
  have h := prop 576 (by decide)
  change Sound Grid.Q n (top d) (First.prior First.Z) (hardTable d) at h
  rw [First.zprior] at h;exact h

def extendWord (w d : ℕ) :=
  SimdWords.mix d (SimdWords.splat d (SimdWords.digit w 0)) (w*SimdWords.radix^d)
def startWords (d : ℕ) : Pair := First.startWords.map (fun w=>extendWord w d)

private theorem digits_extend (w d i : ℕ) :
    SimdWords.digit (extendWord w d) i=SimdWords.digit w (i-d) := by
  rw [extendWord,SimdWords.mix_get]
  by_cases small : i<d
  · rw [if_pos small,SimdWords.digit_splat d _ i (SimdWords.digit_lt ..),if_pos small,
      Nat.sub_eq_zero_of_le small.le]
  · have le : d ≤ i := by omega
    have eq : SimdWords.drop (w*SimdWords.radix^d) d=w := by
      rw [SimdWords.drop,Nat.shiftRight_eq_div_pow,SimdWords.radix,←pow_mul]
      exact Nat.mul_div_cancel _ (by positivity)
    rw [if_neg small,←show d+(i-d)=i by omega,←SimdWords.digit_drop,eq]
    congr 2 <;> omega

private theorem tiny {s : ℤ} (h : s≤ -5632) : Grid.upper s=1 := by
  simp only [Grid.upper,if_neg (by omega : ¬0≤s/128),if_pos (by omega : 44≤(-(s/128)).toNat)]

private theorem mantissa (d i : ℕ) :
    Grid.upper ((4*i:ℕ)-(start d+127:ℕ):ℤ)=
      Grid.upper ((4*(i-d):ℕ)-(First.start+127:ℕ):ℤ) := by
  by_cases h : d ≤ i
  · congr 1;unfold start;omega
  · rw [tiny (by unfold start First.start;omega),tiny (by unfold First.start;omega)]

theorem seed_agrees (d : ℕ) : Agrees words (bound d) (strideTable 4 (seed d)) (startWords d) := by
  intro i hi
  have h := First.startWords_agrees (i-d) (by unfold bound First.shortTop at hi;omega)
  have m := mantissa d i
  simpa only [startWords,Packed.Pair.map,wordTable,words,seed,First.baseTable,strideTable,
    Wheel.Six.seed,digits_extend,m] using h

end LegendreP2.Greaves.SoftRows
