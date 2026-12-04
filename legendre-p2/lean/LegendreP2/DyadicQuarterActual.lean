module

public import LegendreP2.DyadicQuarterRefund
public import LegendreP2.DyadicQuarterWheel
public import LegendreP2.DyadicQuarterDimensions
public import LegendreP2.DyadicBlockMarkCover
public import LegendreP2.DyadicPositiveRow
public import LegendreP2.DyadicScale

@[expose] public section

namespace LegendreP2.DyadicBlockMachine.Fine.Quarter
open BlockSieve DoubleMark Finset
open FiniteSieve.SimdWords (digit)
set_option maxHeartbeats 650000
set_option maxRecDepth 18000

/-- Numerical replay, with witnesses shared by all three physical estimates. -/
def Verified (a B F tail : ℕ) : Prop :=
  ∃s w : Pair, ∃u : Ledger,initial a=some s ∧ run 4241 56 s 792=some w ∧
    audit 212 (w,0,0) 100=some u ∧ B+projected w false 0=S ∧
      tailMarks w=tail ∧ u.2.1+u.2.2=F

attribute [local irreducible] run audit

theorem physical_seed {a n : ℕ} {s : Pair} (hn : 0<n) (ha : 2096≤a)
    (lo : (a:ℝ)≤score (n^2+2*n)) (eq : initial a=some s) : Word 16 n 4241 (primesAt 56) s := by
  simp only [initial,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at eq
  obtain ⟨u,hu,l,hl,rfl⟩:=eq
  rw [show primesAt 56=prefixPrimes 14 from quarter_eq 14]
  intro d j hd scored live
  have q:=accurate hn hd (coordinate_bound hn ha lo live scored)
  have pu:=pack_get hu j live
  have pl:=pack_get hl j live
  simp only [Nat.zero_add] at pu pl
  change -((digit l j:ℝ)/S)≤_ ∧ _≤(digit u j:ℝ)/S
  rw [pu,pl]
  exact q

private theorem base_amount {n a B : ℕ} (hn : 0<n) (z : Dyadic.Z a=212)
    {w : Pair} (full : Word 16 n 4241 (prefixPrimes 212) w) (r : B+projected w false 0=S) :
    (B:ℝ)*firstScale n≤(Dyadic.Q:ℝ)*∑m∈Dyadic.survivors n a,WindowMass.weight n m := by
  rw [DyadicMass.actual_base,Dyadic.cutoff,z,←cutoff_prefix 212]
  obtain ⟨t,state,eq⟩:=project full
  apply base_of_word hn (by decide) state
  rw [eq false 0 (by decide)]
  exact r.le

def Front (n : ℕ) (fee : ℕ→ℕ) : Prop := ∀ i : ℕ,53 ≤ i → i < 236 →
  (S:ℝ)*markRange n 212 1027 (4*i) (4*i+4)≤(fee i:ℝ)*firstScale n

private theorem mark_amount (theta : DyadicPrimeMass.Theta4) {n a budget tail : ℕ}
    (hn : 0<n) (z : Dyadic.Z a=212) {w : Pair} (full : Word 16 n 4241 (prefixPrimes 212) w)
    (fee : ℕ→ℕ) (front : Front n fee) (sumBound : ∑i∈Ico 53 236,fee i≤budget)
    (recorded : tailMarks w=tail) :
    (S:ℝ)*(∑m∈Dyadic.survivors n a,WindowMass.weight n m*WeightedCertificate.debit 1027 m)≤
      ((budget+tail:ℕ):ℝ)*1027*firstScale n := by
  let cost:=fun i=>if i<236 then fee i else readMarks 1027 (4*i) (min 1027 (4*i+4)) w
  have h1 : (∑i∈Ico 53 236,cost i)=∑i∈Ico 53 236,fee i := by
    apply sum_congr rfl;intro i hi;exact if_pos (mem_Ico.mp hi).2
  have h2 : (∑i∈Ico 236 257,cost i)=tailMarks w := by
    apply sum_congr rfl;intro i hi;exact if_neg (not_lt.mpr (mem_Ico.mp hi).1)
  have total : (∑i∈Ico 53 257,cost i)≤budget+tail := by
    rw [←sum_Ico_consecutive cost (m:=53) (n:=236) (k:=257) (by decide) (by decide),h1,h2,recorded]
    exact Nat.add_le_add_right sumBound _
  have h:=whole_mark_bound (n:=n) (z:=212) (Y:=1027) (by decide) cost (scale:=firstScale n) (by
    intro i lo hi
    change 53 ≤ i at lo;change i < 257 at hi
    by_cases frontPart : i<236
    · rw [show cost i=fee i from if_pos frontPart,max_eq_right (by omega),min_eq_right (by omega)]
      exact front i lo frontPart
    · rw [show cost i=readMarks 1027 (4*i) (min 1027 (4*i+4)) w from if_neg frontPart,max_eq_right (by omega)]
      exact sampled_marks theta hn (by omega) (by omega) (min_le_left ..) (by omega) full)
  have raw:=actual_markRange n a 1027 (by decide)
  rw [z] at raw
  have m:=mul_le_mul_of_nonneg_left raw (Nat.cast_nonneg S)
  have p:=mul_le_mul_of_nonneg_right (show ((∑i∈Ico 53 257,cost i:ℕ):ℝ)≤((budget+tail:ℕ):ℝ) by exact_mod_cast total)
    (firstScale_nonneg n)
  change (S:ℝ)*markRange n 212 1027 212 1027≤((∑i∈Ico 53 257,cost i:ℕ):ℝ)*firstScale n at h
  have u:=mul_le_mul_of_nonneg_right (h.trans p) (by norm_num : (0:ℝ)≤1027)
  push_cast at m u ⊢
  linarith only [m,u]

private theorem refund_mono (m : ℕ) {J K Y : ℝ} (le : J≤K) :
    WeightedCertificate.refund J Y m≤WeightedCertificate.refund K Y m := by
  unfold WeightedCertificate.refund
  cases m.primeFactorsList.dedup with
  | nil=>rfl
  | cons p qs=>
    induction qs with
    | nil=>rfl
    | cons q tail ih=>
      simp only [List.map_cons,List.sum_cons]
      exact add_le_add (max_le_max_left _ (by linarith)) ih

theorem row_of_front {C : ℝ} (hd : Cutpoints.Dusart56 C) (theta : DyadicPrimeMass.Theta4)
    {n a B F tail budget k : ℕ} (hn : 0<n) (amin : 2096≤a) (amax : a≤2099)
    (lo : (a:ℝ)≤score (n^2+2*n)) (checked : Verified a B F tail) (fee : ℕ→ℕ)
    (front : Front n fee) (sumBound : ∑i∈Ico 53 236,fee i≤budget)
    (margin : (k:ℤ)≤((B*Dyadic.L a (a+1)/Dyadic.Q:ℕ):ℤ)-((budget+tail:ℕ):ℤ)-Dyadic.D a+F) :
    Dyadic.RowEstimates n a (a+1) k := by
  obtain ⟨s,w,u,seed,stages,fees,base,marks,refundNum⟩:=checked
  have state:=@run_sound C hd n 4241 56 792 s w hn (physical_seed hn amin lo seed) stages
  change Word 16 n 4241 (primesAt 848) w at state
  rw [high_prefix (by decide : 352≤848)] at state
  have z : Dyadic.Z a=212 := by unfold Dyadic.Z;omega
  have y : Dyadic.Y a=1027 := by unfold Dyadic.Y;omega
  have root:=DyadicScale.row hd hn amin lo
  rw [Dyadic.cutoff,z,←cutoff_prefix 212] at root
  have unit : 0<firstScale n := mul_pos (Nat.cast_pos.mpr hn) (V_pos (fun p h=>(mem_prefix.mp h).1))
  have m:=mark_amount theta hn z state fee front sumBound marks
  have r:=refund hd theta hn state fees
  rw [refundNum] at r
  have surv : Dyadic.survivors n 2096=Dyadic.survivors n a := by
    have eq : Dyadic.cutoff 2096=Dyadic.cutoff a := by unfold Dyadic.cutoff;rw [z,show Dyadic.Z 2096=212 by decide]
    unfold Dyadic.survivors
    rw [eq]
  rw [surv] at r
  have adv : (2097:ℝ)≤(a+1:ℕ) := by exact_mod_cast (show 2097≤a+1 by omega)
  have mono:=sum_le_sum (s:=Dyadic.survivors n a) (fun m _=>mul_le_mul_of_nonneg_left
    (refund_mono m (Y:=1027) adv) (show 0≤WindowMass.weight n m by unfold WindowMass.weight WindowMass.rawTent;positivity))
  refine ⟨firstScale n,B,((budget+tail:ℕ):ℤ),(F:ℤ),unit,?_,base_amount hn z state base,?_,?_,margin⟩
  · simpa only [z,Nat.cast_ofNat,firstScale] using root
  · rw [y];exact_mod_cast m
  · rw [y];exact_mod_cast r.trans (mul_le_mul_of_nonneg_left mono (Nat.cast_nonneg S))

end LegendreP2.DyadicBlockMachine.Fine.Quarter
