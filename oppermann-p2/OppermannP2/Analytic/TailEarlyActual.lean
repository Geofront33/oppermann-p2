import OppermannP2.Analytic.TailA8Upstream
import OppermannP2.Analytic.TailModel
import OppermannP2.Analytic.TailEnvelope
import OppermannP2.Analytic.Volume
import LegendreP2.RosserModulusLimit

/-! The finite tail's actual hard-window expansion for the six added A10 rows.

The optional A8 dependency is in the sibling Legendre workspace. Use
`lake env zsh -c 'LEAN_PATH="$PWD/../legendre-p2/lean/.lake/build/lib/lean:$LEAN_PATH" lean OppermannP2/Analytic/TailEarlyActual.lean'`.
-/

namespace OppermannP2.TailEarlyActual

open Finset Real
open LegendreP2 Rosser ScoredSieve
open scoped Classical

noncomputable section

private def valueAt (B : Band) (side : Bool) (j : ℕ) : ℝ :=
  if side then B.upper j else B.lower j

private theorem signed_indicator (xs : List ℕ) (m : ℕ)
    (pr : ∀ p ∈ xs, p.Prime) (nd : xs.Nodup) :
    Rosser.value (fun p => if p ∣ m then 1 else 0) xs =
      (if xs.prod ∣ m then (-1:ℝ)^xs.length else 0) := by
  induction xs with
  | nil => simp [Rosser.value]
  | cons p ps ih =>
    have pp := pr p List.mem_cons_self
    have tail (q : ℕ) (hq : q∈ps) := pr q (List.mem_cons_of_mem _ hq)
    obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp nd
    have coprime : p.Coprime ps.prod := by
      rw [Nat.Prime.coprime_iff_not_dvd pp]
      intro dvd
      obtain ⟨q,hq,pq⟩ := pp.prime.dvd_prod_iff.mp dvd
      exact fresh (((Nat.prime_dvd_prime_iff_eq pp (tail q hq)).mp pq).symm ▸ hq)
    have divides : p*ps.prod∣m ↔ p∣m ∧ ps.prod∣m :=
      ⟨fun h ↦ ⟨(dvd_mul_right p ps.prod).trans h,(dvd_mul_left ps.prod p).trans h⟩,
        fun h ↦ coprime.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    have htail := ih tail distinct
    unfold Rosser.value at htail ⊢
    simp only [List.map_cons,List.prod_cons,List.length_cons,htail,divides,pow_succ]
    by_cases a : p∣m <;> by_cases b : ps.prod∣m <;> simp [a,b,mul_comm]

private theorem evaluate_indicator (ss : List SieveStep) (side : Bool) (j m : ℕ)
    (pr : ∀ s ∈ ss,s.prime.Prime) (nd : (ss.map SieveStep.prime).Nodup) :
    valueAt (evaluate (dividesIndicator m) ss) side j =
      ∑ d ∈ moduli ss side j, modulusSign d * (if d ∣ m then 1 else 0) := by
  have point : dividesIndicator m = (fun s : SieveStep => if s.prime ∣ m then 1 else 0) := by
    funext s
    by_cases h : s.prime ∣ m <;> simp [dividesIndicator,h]
  rw [point, valueAt, evaluate_monomials (fun p => if p ∣ m then 1 else 0) ss side j,
    sum_moduli ss pr nd]
  apply congrArg List.sum
  apply List.map_congr_left
  intro xs hx
  have sub := monomial_sublist hx
  rw [signed_indicator xs m (fun p hp ↦ by
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (sub.subset hp)
    exact pr s hs) (nd.sublist sub)]
  split <;> simp

private theorem reciprocal_value (xs : List ℕ) :
    Rosser.value (fun p => (p:ℝ)⁻¹) xs = (-1:ℝ)^xs.length * (xs.prod:ℝ)⁻¹ := by
  induction xs with
  | nil => simp [Rosser.value]
  | cons p ps ih =>
    unfold Rosser.value at ih ⊢
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.cast_mul,ih,pow_succ,mul_inv_rev]
    ring

private theorem evaluate_mean (ss : List SieveStep) (side : Bool) (j : ℕ)
    (pr : ∀ s ∈ ss,s.prime.Prime) (nd : (ss.map SieveStep.prime).Nodup) :
    valueAt (Rosser.Groups.model ss) side j =
      ∑ d ∈ moduli ss side j, modulusSign d * (d:ℝ)⁻¹ := by
  rw [valueAt, Rosser.Groups.model, evaluate_monomials (fun p => (p:ℝ)⁻¹) ss side j,
    sum_moduli ss pr nd]
  exact congrArg List.sum (List.map_congr_left fun xs _ ↦ reciprocal_value xs)

private def multipleMass (A X k : ℕ) : ℝ :=
  ∑ m ∈ Ioc A X, if k ∣ m then 1 else 0

private theorem multipleMass_initial (X k : ℕ) :
    multipleMass 0 X k = ((X/k:ℕ):ℝ) := by
  have sets : (Ioc (0:ℕ) X).filter (fun m => k ∣ m) =
      (range X.succ).filter (fun m => m ≠ 0 ∧ k ∣ m) := by
    ext m
    simp only [mem_filter, mem_Ioc, mem_range]
    omega
  rw [multipleMass, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, sets, Nat.card_multiples']

/-- Count actual positive multiples in the half-open integer interval.
The floor remainder has the same sign convention as the A6 rectangles. -/
theorem multipleMass_eq {A X : ℕ} (hAX : A ≤ X) (k : ℕ) :
    multipleMass A X k = ((X-A:ℕ):ℝ)/k + Bilinear.remainder A X k := by
  have sets : Ioc (0:ℕ) X = Ioc 0 A ∪ Ioc A X := by
    ext m
    simp only [mem_union, mem_Ioc]
    omega
  have disj : Disjoint (Ioc (0:ℕ) A) (Ioc A X) :=
    disjoint_left.mpr (fun m ha hx => (not_lt_of_ge (mem_Ioc.mp ha).2) (mem_Ioc.mp hx).1)
  have h : multipleMass 0 A k + multipleMass A X k = multipleMass 0 X k := by
    unfold multipleMass
    rw [← sum_union disj,sets]
  rw [multipleMass_initial, multipleMass_initial] at h
  have cast_floor (m : ℕ) : ((⌊(m:ℝ)/k⌋:ℤ):ℝ) = ((m/k:ℕ):ℝ) := by
    rw [Int.floor_div_natCast, Int.floor_natCast]
    rw [← Int.natCast_ediv]
    norm_cast
  unfold Bilinear.remainder
  rw [Nat.cast_sub hAX,cast_floor,cast_floor]
  linarith only [h]

/-- The pointwise Rosser polynomial counted on the quotient by the mark.
The case q=1 is the same formula for the ordinary sieve. -/
def countedSieve (A X q : ℕ) (ss : List SieveStep) (side : Bool) (j : ℕ) : ℝ :=
  ∑ m ∈ Ioc A X, if q ∣ m then valueAt (evaluate (dividesIndicator (m/q)) ss) side j else 0

/-- Signed discrepancy for the actual support of either Rosser polynomial. -/
def signedFloor (A X q : ℕ) (ss : List SieveStep) (side : Bool) (j : ℕ) : ℝ :=
  ∑ d ∈ moduli ss side j, modulusSign d * Bilinear.remainder A X ((q*d:ℕ):ℝ)

private theorem countedSieve_expand (A X q : ℕ)
    (ss : List SieveStep) (side : Bool) (j : ℕ)
    (pr : ∀ s ∈ ss,s.prime.Prime) (nd : (ss.map SieveStep.prime).Nodup) :
    countedSieve A X q ss side j =
      ∑ d ∈ moduli ss side j, modulusSign d * multipleMass A X (q*d) := by
  unfold countedSieve multipleMass
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  by_cases hq : q∣m
  · rw [if_pos hq, evaluate_indicator ss side j (m/q) pr nd]
    simp only [Nat.dvd_div_iff_mul_dvd hq]
  · rw [if_neg hq]
    symm
    apply sum_eq_zero
    intro d _
    have h : ¬ q*d ∣ m := fun dvd ↦ hq ((dvd_mul_right q d).trans dvd)
    simp [h]

/-- The analytic main term and the exact signed floor sum for a hard
interval. No cancellation estimate is used in this expansion. -/
theorem countedSieve_eq {A X q : ℕ} (hAX : A ≤ X)
    (ss : List SieveStep) (side : Bool) (j : ℕ)
    (pr : ∀ s ∈ ss,s.prime.Prime) (nd : (ss.map SieveStep.prime).Nodup) :
    countedSieve A X q ss side j = ((X-A:ℕ):ℝ)/q * valueAt (Rosser.Groups.model ss) side j +
      signedFloor A X q ss side j := by
  rw [countedSieve_expand A X q ss side j pr nd,evaluate_mean ss side j pr nd]
  unfold signedFloor
  rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  rw [multipleMass_eq hAX,mul_add]
  congr 1
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

private def listRough (ss : List SieveStep) (m : ℕ) : Prop :=
  ∀ s ∈ ss, ¬s.prime ∣ m

private theorem brackets (ss : List SieveStep) (m j : ℕ) :
    valueAt (evaluate (dividesIndicator m) ss) false j ≤ (if listRough ss m then 1 else 0) ∧
      (if listRough ss m then 1 else 0) ≤ valueAt (evaluate (dividesIndicator m) ss) true j := by
  have h := pointwise_brackets ss m j
  by_cases rough : ∀ s∈ss, ¬s.prime ∣ m
  · rw [if_pos (show listRough ss m from rough)]
    simpa only [valueAt, if_pos rough, Bool.false_eq_true, ite_false, ite_true] using h
  · rw [if_neg (show ¬listRough ss m from rough)]
    simpa only [valueAt, if_neg rough, Bool.false_eq_true, ite_false, ite_true] using h

private theorem listRough_iff {ss : List SieveStep} {z : ℝ} {m : ℕ}
    (nonzero : m ≠ 0)
    (mem : ∀ p : ℕ, p ∈ ss.map SieveStep.prime ↔ p.Prime ∧ (p:ℝ) < z) :
    listRough ss m ↔ ∀ p ∈ m.primeFactors, z ≤ (p:ℝ) := by
  constructor
  · intro h p hp
    by_contra! small
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp
      ((mem p).mpr ⟨Nat.prime_of_mem_primeFactors hp,small⟩)
    exact h s hs (Nat.dvd_of_mem_primeFactors hp)
  · intro h s hs divides
    obtain ⟨prime,small⟩ := (mem s.prime).mp (List.mem_map.mpr ⟨s,hs,rfl⟩)
    exact small.not_ge (h _ (prime.mem_primeFactors divides nonzero))

private def markedCount (A X : ℕ) (z : ℝ) (p : ℕ) : ℝ :=
  ∑ m ∈ TailModel.hardSupport A X z, if p ∣ m then 1 else 0

private theorem lower_actual_le (A X : ℕ) (z : ℝ) (ss : List SieveStep) (j : ℕ)
    (mem : ∀ p : ℕ, p ∈ ss.map SieveStep.prime ↔ p.Prime ∧ (p:ℝ) < z) :
    countedSieve A X 1 ss false j ≤ ((TailModel.hardSupport A X z).card:ℝ) := by
  unfold countedSieve TailModel.hardSupport
  simp only [one_dvd, Nat.div_one, ite_true]
  rw [← mul_one ((#_ : ℕ):ℝ), ← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_le_sum fun m hm ↦ ?_
  have nz : m ≠ 0 := Nat.ne_zero_of_lt (mem_Ioc.mp hm).1
  have h := (brackets ss m j).1
  rw [listRough_iff nz mem] at h
  by_cases rough : ∀ p∈m.primeFactors, z ≤ (p:ℝ)
  · simpa only [if_pos rough] using h
  · simpa only [if_neg rough] using h

private theorem marked_actual_le (A X : ℕ) (z : ℝ) (ss : List SieveStep) (p j : ℕ)
    (mem : ∀ p : ℕ, p ∈ ss.map SieveStep.prime ↔ p.Prime ∧ (p:ℝ) < z) :
    markedCount A X z p ≤ countedSieve A X p ss true j := by
  unfold markedCount TailModel.hardSupport countedSieve
  rw [sum_filter]
  apply sum_le_sum
  intro m hm
  have nz : m ≠ 0 := Nat.ne_zero_of_lt (mem_Ioc.mp hm).1
  by_cases hdiv : p ∣ m
  · have implication (rough : ∀ q ∈ m.primeFactors,z ≤ (q:ℝ)) : listRough ss (m/p) := by
      intro s hs div
      have ⟨prime,small⟩ := (mem s.prime).mp (List.mem_map.mpr ⟨s,hs,rfl⟩)
      have divides : s.prime ∣ m := (dvd_mul_left s.prime p).trans ((Nat.dvd_div_iff_mul_dvd hdiv).mp div)
      exact small.not_ge (rough _ (prime.mem_primeFactors divides nz))
    simp only [if_pos hdiv]
    apply le_trans _ (brackets ss (m/p) j).2
    by_cases rough : ∀ q ∈ m.primeFactors,z ≤ (q:ℝ)
    · rw [if_pos rough,if_pos (implication rough)]
    · rw [if_neg rough]
      split <;> norm_num
  · simp [hdiv]

/-- The physical debit before division by the marked prime. -/
def markWeight (L : ℝ) (p : ℕ) : ℝ := 1-(263/125:ℝ)*(log (p:ℝ)/L)

private theorem cutoff_iff_weight {L : ℝ} (pos : 0<L) {p : ℕ} (hp : p.Prime) :
    0 < markWeight L p ↔ (p:ℝ) < exp ((125/263:ℝ)*L) := by
  rw [←Real.log_lt_iff_lt_exp (Nat.cast_pos.mpr hp.pos)]
  unfold markWeight
  rw [←mul_div_assoc, sub_pos, div_lt_iff₀ pos]
  constructor <;> intro h <;> linarith only [h]

private theorem hardWeight_debits {A B X m : ℕ} (hL : 0<log (X:ℝ))
    (hm : m∈TailModel.hardSupport A B (exp ((31/250:ℝ)*log (X:ℝ)))) :
    TailModel.hardWeight X m = 112/125 -
      ∑ p ∈ TailA8Upstream.markedPrimes (log (X:ℝ)), if p∣m then markWeight (log (X:ℝ)) p else 0 := by
  let L := log (X:ℝ)
  let P := TailA8Upstream.markedPrimes L
  let edge := exp ((125/263:ℝ)*L)
  have loc := mem_filter.mp hm
  have nz : m ≠ 0 := Nat.ne_zero_of_lt (mem_Ioc.mp loc.1).1
  have same : m.primeFactors.filter (fun p : ℕ => (p:ℝ)<edge) = P.filter (fun p => p∣m) := by
    ext p
    rw [mem_filter,mem_filter,TailA8Upstream.mem_markedPrimes]
    constructor
    · rintro ⟨hp,high⟩
      exact ⟨⟨Nat.prime_of_mem_primeFactors hp,loc.2 p hp,high⟩,Nat.dvd_of_mem_primeFactors hp⟩
    · rintro ⟨⟨prime,_,high⟩,div⟩
      exact ⟨prime.mem_primeFactors div nz,high⟩
  have debit :
      (∑ p ∈ m.primeFactors, max 0 (markWeight L p)) =
        ∑ p ∈ P, if p∣m then markWeight L p else 0 := by
    rw [←sum_filter,←same,sum_filter]
    apply sum_congr rfl
    intro p hp
    let prime := Nat.prime_of_mem_primeFactors hp
    by_cases h : (p:ℝ)<edge
    · rw [if_pos h,max_eq_right ((cutoff_iff_weight hL prime).mpr h).le]
    · rw [if_neg h,max_eq_left (le_of_not_gt (mt (cutoff_iff_weight hL prime).mp h))]
  unfold TailModel.hardWeight
  simp only [show (3-(263/125):ℝ)=(112/125:ℝ) by norm_num]
  rw [←debit]
  congr 1
  apply sum_congr rfl
  intro p _
  unfold markWeight L
  rw [mul_div_assoc]

private theorem hardWeight_sum (A B X : ℕ) (hl : 0<log (X:ℝ)) :
    let L := log (X:ℝ)
    let z := exp ((31/250:ℝ)*L)
    let S := TailModel.hardSupport A B z
    (∑ m∈S,TailModel.hardWeight X m) =
      (112/125)*((S.card:ℕ):ℝ) -
        ∑ p ∈ TailA8Upstream.markedPrimes L, markWeight L p * markedCount A B z p := by
  dsimp only
  have expansion := sum_congr (s₁:=TailModel.hardSupport A B (exp ((31/250:ℝ)*log (X:ℝ))))
    rfl (fun m hm ↦ hardWeight_debits hl hm)
  rw [expansion]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  congr 1
  · ring
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  unfold markedCount
  rw [mul_sum]
  apply sum_congr rfl
  intro m _
  split <;> simp

abbrev zCut (L : ℝ) : ℝ := exp ((31/250:ℝ)*L)

def lowerRank (L : ℝ) : ℕ :=
  ⌊(11/20:ℝ)*L/(log 2/4)⌋₊

def upperRank (L : ℝ) (p : ℕ) : ℕ :=
  let t := log (p:ℝ)/L
  ⌊min (11/20-t) (2*(14/29-t))*L/(log 2/4)⌋₊

private def signedActual (A B X : ℕ) (ss : List SieveStep) (j : ℕ) (rank : ℕ → ℕ) : ℝ :=
  (112/125)*signedFloor A B 1 ss false j
    - ∑ p ∈ TailA8Upstream.markedPrimes (log (X:ℝ)),
        markWeight (log (X:ℝ)) p * signedFloor A B p ss true (rank p)

/-- The unnormalized signed A6 remainder on `(A,B]` for an ordinary
schedule whose full-sieve cutoff is `cap`. -/
def signedFloorAt (A B X cap : ℕ) : ℝ :=
  let L := log (X:ℝ)
  signedActual A B X (atThreshold cap (zCut L)) (lowerRank L) (upperRank L)

/-- The signed remainder using the early schedule at score 1792. -/
def earlySignedFloorAt (A B X : ℕ) : ℝ := signedFloorAt A B X 1792

/-- The signed remainder when the interval ends at its reference height. -/
abbrev earlySignedFloor (A X : ℕ) : ℝ := earlySignedFloorAt A X X

private theorem normalized_expansion {A B X : ℕ} (hAX : A<B) (hL : 0<log (X:ℝ))
    (ss : List SieveStep) (j : ℕ) (rank : ℕ → ℕ)
    (mem : ∀ p : ℕ, p ∈ ss.map SieveStep.prime ↔ p.Prime ∧ (p:ℝ)<zCut (log (X:ℝ)))
    (pr : ∀ s∈ss, s.prime.Prime) (nd : (ss.map SieveStep.prime).Nodup)
    (Vpos : 0<density mass ss) :
    let L := log (X:ℝ)
    let V := density mass ss
    let H : ℝ := ((B-A:ℕ):ℝ)
    let band := Rosser.Groups.model ss
    let S := TailModel.hardSupport A B (zCut L)
    (112/125)*(band.lower j/V) -
      (∑ p ∈ TailA8Upstream.markedPrimes L, TailA8Upstream.markCharge L p*(band.upper (rank p)/V))
      + signedActual A B X ss j rank/H/V ≤
        (∑ m∈S,TailModel.hardWeight X m)/H/V := by
  let L := log (X:ℝ)
  let V := density mass ss
  let H : ℝ := ((B-A:ℕ):ℝ)
  let band := Rosser.Groups.model ss
  let P := TailA8Upstream.markedPrimes L
  let S := TailModel.hardSupport A B (zCut L)
  have Hp : 0<H := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hAX)
  have Vp : 0<V := Vpos
  have markNN (p : ℕ) (hp : p∈P) : 0 ≤ markWeight L p := by
    have mark := TailA8Upstream.mem_markedPrimes.mp hp
    exact ((cutoff_iff_weight hL mark.1).mpr mark.2.2).le
  have termBase := lower_actual_le A B (zCut L) ss j mem
  have termMarks : (∑ p∈P,markWeight L p*markedCount A B (zCut L) p) ≤
      ∑ p∈P,markWeight L p*countedSieve A B p ss true (rank p) :=
    sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
      (marked_actual_le A B (zCut L) ss p (rank p) mem) (markNN p hp)
  have bound : (112/125:ℝ)*countedSieve A B 1 ss false j -
      (∑ p∈P,markWeight L p*countedSieve A B p ss true (rank p)) ≤
        ∑ m∈S,TailModel.hardWeight X m := by
    rw [hardWeight_sum A B X hL]
    exact sub_le_sub (mul_le_mul_of_nonneg_left termBase (by norm_num)) termMarks
  have base : countedSieve A B 1 ss false j = H*band.lower j + signedFloor A B 1 ss false j := by
    simpa [valueAt,H,band] using countedSieve_eq (q:=1) hAX.le ss false j pr nd
  have marks : (∑ p∈P,markWeight L p*countedSieve A B p ss true (rank p)) =
      H*(∑ p∈P,TailA8Upstream.markCharge L p*band.upper (rank p)) +
        ∑ p∈P,markWeight L p*signedFloor A B p ss true (rank p) := by
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    rw [countedSieve_eq hAX.le ss true (rank p) pr nd, mul_add]
    simp only [valueAt, ite_true, band, H, TailA8Upstream.markCharge, markWeight]
    ring
  have fraction : (∑ p∈P,TailA8Upstream.markCharge L p*(band.upper (rank p)/V)) =
      (∑ p∈P,TailA8Upstream.markCharge L p*band.upper (rank p))/V := by
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro p hp
    ring
  rw [base,marks] at bound
  change (112/125)*(band.lower j/V) -
      (∑ p∈P,TailA8Upstream.markCharge L p*(band.upper (rank p)/V)) +
        signedActual A B X ss j rank/H/V ≤ (∑ m∈S,TailModel.hardWeight X m)/H/V
  rw [fraction]
  apply le_trans _ (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right bound Hp.le) Vp.le)
  apply le_of_eq
  unfold signedActual
  field_simp [Hp.ne', Vp.ne']
  ring

/-- The scored ordinary-minus-marked model at an arbitrary schedule cap. -/
def normalizedMainAt (L : ℝ) (cap : ℕ) : ℝ :=
  let ss := atThreshold cap (zCut L)
  let V := density mass ss
  let band := Rosser.Groups.model ss
  (112/125)*(band.lower (lowerRank L)/V) -
    ∑ p ∈ TailA8Upstream.markedPrimes L, TailA8Upstream.markCharge L p*(band.upper (upperRank L p)/V)

/-- The physical sieve density agrees with the normalization volume whenever
all primes below `z` fit into the chosen score cap. -/
theorem density_at_cap {z : ℝ} {cap : ℕ} (fits : z^4 ≤ (2:ℝ)^cap) :
    density mass (atThreshold cap z) = Volume.sieveVolume z := by
  rw [TailA8Upstream.threshold_density fits, Volume.sieveVolume]
  congr 1

/-- The exact main model and signed floor remainder lower-bound the actual
Richert sum whenever the score cap includes the whole prime cutoff. -/
theorem normalized_at_cap {A B X cap : ℕ} (hAX : A < B) (hL : 0 < log (X:ℝ))
    (fits : (zCut (log (X:ℝ)))^4 ≤ (2:ℝ)^cap) :
    let L := log (X:ℝ)
    let V := Volume.sieveVolume (zCut L)
    let H : ℝ := ((B-A:ℕ):ℝ)
    let S := TailModel.hardSupport A B (zCut L)
    normalizedMainAt L cap + signedFloorAt A B X cap/H/V ≤
      (∑ m∈S,TailModel.hardWeight X m)/H/V := by
  let L := log (X:ℝ)
  let ss := atThreshold cap (zCut L)
  have mem (p : ℕ) : p∈ss.map SieveStep.prime ↔ p.Prime ∧ (p:ℝ)<zCut L := threshold_mem fits
  have prime (s : SieveStep) (hs : s∈ss) : s.prime.Prime :=
    ((mem s.prime).mp (List.mem_map.mpr ⟨s,hs,rfl⟩)).1
  have nd : (ss.map SieveStep.prime).Nodup :=
    (DyadicRosserSchedule.nd noClip cap).sublist ((List.filter_sublist ..).map _)
  have densityEq := density_at_cap fits
  have Vpos : 0<density mass ss := densityEq ▸ Volume.sieveVolume_pos _
  have normalized := normalized_expansion hAX hL ss (lowerRank L) (upperRank L) mem prime nd Vpos
  dsimp only at normalized ⊢
  change normalizedMainAt L cap + signedFloorAt A B X cap / _ / density mass ss ≤
    _ / _ / density mass ss
    at normalized
  rwa [densityEq] at normalized

private opaque earlySelection (L : ℝ) :
    {ss : List SieveStep // ss = atThreshold 1792 (zCut L)} := ⟨_,rfl⟩

def earlySteps (L : ℝ) : List SieveStep := (earlySelection L).1

theorem earlySteps_eq (L : ℝ) : earlySteps L = atThreshold 1792 (zCut L) :=
  (earlySelection L).2

/-- The exact normalized early model plus its actual signed discrepancy
lower-bounds the physical Richert sum. -/
theorem early_normalizedAt {A B X : ℕ} (hAX : A<B) (hL : 2490≤log (X:ℝ))
    (hi : TailEarlyRows.cutoffScore (log (X:ℝ))≤1787) :
    let L := log (X:ℝ)
    let V := Volume.sieveVolume (zCut L)
    let H : ℝ := ((B-A:ℕ):ℝ)
    let S := TailModel.hardSupport A B (zCut L)
    TailA8Upstream.earlyMain L (TailA8Upstream.markedPrimes L) + earlySignedFloorAt A B X/H/V ≤
      (∑ m∈S,TailModel.hardWeight X m)/H/V := by
  let L := log (X:ℝ)
  let ss := earlySteps L
  have schedule : ss = atThreshold 1792 (zCut L) := earlySteps_eq L
  have mem (p : ℕ) : p∈ss.map SieveStep.prime ↔ p.Prime ∧ (p:ℝ)<zCut L := by
    rw [schedule]
    exact ScoredSieve.threshold_mem (TailA8Upstream.early_cutoff_fits hi)
  have prime (s : SieveStep) (hs : s∈ss) : s.prime.Prime :=
    ((mem s.prime).mp (List.mem_map.mpr ⟨s,hs,rfl⟩)).1
  have nd : (ss.map SieveStep.prime).Nodup := by
    rw [schedule]
    exact (DyadicRosserSchedule.nd noClip 1792).sublist ((List.filter_sublist ..).map _)
  have densityEq : density mass ss = Volume.sieveVolume (zCut L) := by
    rw [schedule,density_at_cap (TailA8Upstream.early_cutoff_fits hi)]
  have Vpos : 0<density mass ss := densityEq ▸ Volume.sieveVolume_pos _
  have hLp : 0<log (X:ℝ) := by linarith only [hL]
  have normalized := normalized_expansion hAX hLp ss (lowerRank L) (upperRank L) mem prime nd Vpos
  dsimp only at normalized ⊢
  unfold earlySignedFloorAt signedFloorAt TailA8Upstream.earlyMain
  dsimp only
  rw [←schedule,←densityEq]
  exact normalized

theorem early_normalized {A X : ℕ} (hAX : A<X) (hL : 2490≤log (X:ℝ))
    (hi : TailEarlyRows.cutoffScore (log (X:ℝ))≤1787) :
    let L := log (X:ℝ)
    let V := Volume.sieveVolume (zCut L)
    let H : ℝ := ((X-A:ℕ):ℝ)
    let S := TailModel.hardSupport A X (zCut L)
    TailA8Upstream.earlyMain L (TailA8Upstream.markedPrimes L) + earlySignedFloor A X/H/V ≤
      (∑ m∈S,TailModel.hardWeight X m)/H/V :=
  early_normalizedAt hAX hL hi

/-- A6 at square-root length normalization for the selected floor sum. -/
def A6BoundAtCap (A B X cap : ℕ) : Prop :=
  let L := log (X:ℝ)
  |signedFloorAt A B X cap| ≤
    sqrt (X:ℝ) * Volume.sieveVolume (zCut L) * TailEnvelope.envelope L

abbrev A6BoundAt (A B X : ℕ) : Prop := A6BoundAtCap A B X 1792

abbrev A6Bound (A X : ℕ) : Prop := A6BoundAt A X X

/-- The exact analytic error estimate needed by the early main term,
including the length correction for a half interval. -/
theorem early_mass_of_A6At {A B X : ℕ} (hAX : A<B) (hL : 2490≤log (X:ℝ))
    (hi : TailEarlyRows.cutoffScore (log (X:ℝ))≤1787)
    (length : (99/100:ℝ)*sqrt (X:ℝ) ≤ ((B-A:ℕ):ℝ))
    (main : 0.00605 < TailA8Upstream.earlyMain (log (X:ℝ))
      (TailA8Upstream.markedPrimes (log (X:ℝ))))
    (A6 : A6BoundAt A B X) :
    let L := log (X:ℝ)
    let V := Volume.sieveVolume (zCut L)
    let H : ℝ := ((B-A:ℕ):ℝ)
    let S := TailModel.hardSupport A B (zCut L)
    0.000001 < (∑ m∈S,TailModel.hardWeight X m)/H/V := by
  let L := log (X:ℝ)
  let V := Volume.sieveVolume (zCut L)
  let H : ℝ := ((B-A:ℕ):ℝ)
  have Hp : 0<H := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hAX)
  have Vp : 0<V := Volume.sieveVolume_pos _
  have root : 0 ≤ sqrt (X:ℝ) := sqrt_nonneg _
  have target : |earlySignedFloorAt A B X/H/V| ≤ (100/99)*0.00598 := by
    rw [abs_div,abs_div,abs_of_pos Hp,abs_of_pos Vp, div_le_iff₀ Vp,div_le_iff₀ Hp]
    apply A6.trans
    have one := mul_le_mul_of_nonneg_left (TailEnvelope.envelope_lt hL).le (mul_nonneg root Vp.le)
    have two := mul_le_mul_of_nonneg_right length
      (show 0 ≤ (100/99:ℝ)*0.00598*V by positivity)
    nlinarith only [one,two]
  have exposure := early_normalizedAt hAX hL hi
  change 0.000001 < (∑ m∈TailModel.hardSupport A B (zCut L), TailModel.hardWeight X m)/H/V
  have low := (abs_le.mp target).1
  exact (show (0.000001:ℝ) <
    TailA8Upstream.earlyMain L (TailA8Upstream.markedPrimes L) + earlySignedFloorAt A B X/H/V by
      linarith only [main,low]).trans_le exposure

theorem early_mass_of_A6 {A X : ℕ} (hAX : A<X) (hL : 2490≤log (X:ℝ))
    (hi : TailEarlyRows.cutoffScore (log (X:ℝ))≤1787)
    (length : (99/100:ℝ)*sqrt (X:ℝ) ≤ ((X-A:ℕ):ℝ))
    (main : 0.00605 < TailA8Upstream.earlyMain (log (X:ℝ))
      (TailA8Upstream.markedPrimes (log (X:ℝ))))
    (A6 : A6Bound A X) :
    let L := log (X:ℝ)
    let V := Volume.sieveVolume (zCut L)
    let H : ℝ := ((X-A:ℕ):ℝ)
    let S := TailModel.hardSupport A X (zCut L)
    0.000001 < (∑ m∈S,TailModel.hardWeight X m)/H/V :=
  early_mass_of_A6At hAX hL hi length main A6

/-- If both endpoint scores belong to the six added rows, the actual
half-interval conclusion follows from their checked model and A6. -/
theorem holdsAt_of_early_A6 {n : ℕ} (hn : 199≤n)
    (theta : DyadicPrimeMass.Theta4)
    (height : ∀ r, 2490≤log ((TailModel.ends n r).2:ℝ))
    (lo : ∀ r, 1782 ≤ TailEarlyRows.cutoffScore (log ((TailModel.ends n r).2:ℝ)))
    (hi : ∀ r, TailEarlyRows.cutoffScore (log ((TailModel.ends n r).2:ℝ)) ≤ 1787)
    (main : ∀ L : ℝ, 2490≤L → 1782 ≤ TailEarlyRows.cutoffScore L →
      TailEarlyRows.cutoffScore L ≤ 1787 →
      0.00605 < TailA8Upstream.earlyMain L (TailA8Upstream.markedPrimes L))
    (A6 : ∀ r, A6Bound (TailModel.ends n r).1 (TailModel.ends n r).2) : HoldsAt n := by
  let V (r : Bool) := Volume.sieveVolume (zCut (log ((TailModel.ends n r).2:ℝ)))
  apply TailModel.holdsAt_of_normalized_hardWeight hn V height
    (fun r ↦ ExplicitPrimeEstimates.tail_density theta (height r))
  intro r
  have geo := TailModel.half_geometry hn r
  exact early_mass_of_A6 geo.1 (height r) (hi r) geo.2.2.le
    (main _ (height r) (lo r) (hi r)) (A6 r)

/-- Use the repaired A8 input restricted to its actual prime blocks. -/
theorem holdsAt_of_early_A6_theta {n : ℕ} (hn : 199≤n)
    (theta : DyadicPrimeMass.Theta4) (root : ExplicitPrimeEstimates.ThetaRoot)
    (height : ∀ r, 2490≤log ((TailModel.ends n r).2:ℝ))
    (lo : ∀ r, 1782 ≤ TailEarlyRows.cutoffScore (log ((TailModel.ends n r).2:ℝ)))
    (hi : ∀ r, TailEarlyRows.cutoffScore (log ((TailModel.ends n r).2:ℝ)) ≤ 1787)
    (A6 : ∀ r, A6Bound (TailModel.ends n r).1 (TailModel.ends n r).2) : HoldsAt n :=
  holdsAt_of_early_A6 hn theta height lo hi
    (fun _ hL low high ↦ TailA8Upstream.earlyActualMain_floor
      (TailA8Upstream.butheA8_of_thetaRoot root) theta hL low high) A6

/-- Actual ordinary lower support as a finite set of integer moduli. -/
def ordinaryModuli (L : ℝ) : Finset ℕ := moduli (earlySteps L) false (lowerRank L)

/-- Actual upper support at the rank selected for a particular marked prime. -/
def markedModuli (L : ℝ) (p : ℕ) : Finset ℕ := moduli (earlySteps L) true (upperRank L p)

/-- The signed floor sum displayed on the actual cap-dependent supports. -/
theorem signedFloorAt_eq (A B X cap : ℕ) :
    let L := log (X:ℝ)
    let ss := atThreshold cap (zCut L)
    signedFloorAt A B X cap =
      (112/125:ℝ) * (∑ d ∈ moduli ss false (lowerRank L), modulusSign d * Bilinear.remainder A B d) -
      ∑ p ∈ TailA8Upstream.markedPrimes L, markWeight L p *
        (∑ d ∈ moduli ss true (upperRank L p), modulusSign d * Bilinear.remainder A B ((p*d:ℕ):ℝ)) := by
  simp only [signedFloorAt,signedActual,signedFloor,one_mul]

theorem earlySignedFloorAt_eq (A B X : ℕ) :
    let L := log (X:ℝ)
    earlySignedFloorAt A B X =
      (112/125:ℝ) * (∑ d ∈ ordinaryModuli L, modulusSign d * Bilinear.remainder A B d) -
      ∑ p ∈ TailA8Upstream.markedPrimes L, markWeight L p *
        (∑ d ∈ markedModuli L p, modulusSign d * Bilinear.remainder A B ((p*d:ℕ):ℝ)) := by
  simpa only [earlySignedFloorAt,ordinaryModuli,markedModuli,earlySteps_eq] using signedFloorAt_eq A B X 1792

theorem earlySignedFloor_eq (A X : ℕ) :
    let L := log (X:ℝ)
    earlySignedFloor A X =
      (112/125:ℝ) * (∑ d ∈ ordinaryModuli L, modulusSign d * Bilinear.remainder A X d) -
      ∑ p ∈ TailA8Upstream.markedPrimes L, markWeight L p *
        (∑ d ∈ markedModuli L p, modulusSign d * Bilinear.remainder A X ((p*d:ℕ):ℝ)) :=
  earlySignedFloorAt_eq A X X

private abbrev descending (ss : List SieveStep) : Prop :=
  ss.Pairwise (fun a b => b.prime<a.prime ∧ b.score≤a.score)

private theorem upper_power {ss : List SieveStep} {j d : ℕ}
    (order : descending ss) (prime : ∀ s∈ss,s.prime.Prime)
    (score : ∀ s∈ss,s.prime^4≤(2:ℕ)^s.score)
    (hd : d∈moduli ss true j) : d^4≤(2:ℕ)^j := by
  by_cases one : d=1
  · simp only [one,one_pow]
    exact Nat.one_le_pow _ _ (by decide)
  · exact (Nat.pow_le_pow_left (show d≤4*d by omega) 4).trans
      (upper_modulus_limit order prime score hd one).1.le

private theorem lower_power {ss : List SieveStep} {j d : ℕ}
    (order : descending ss) (prime : ∀ s∈ss,s.prime.Prime)
    (score : ∀ s∈ss,s.prime^4≤(2:ℕ)^s.score)
    (cap : ∀ s∈ss,s.score≤j)
    (hd : d∈moduli ss false j) : d^4≤(2:ℕ)^j := by
  obtain ⟨xs,hxs,eq⟩ := mem_moduli.mp hd
  subst d
  clear hd
  induction ss with
  | nil =>
    have e : xs=[] := by simpa [monomials] using hxs
    subst xs
    exact Nat.one_le_pow _ _ (by decide)
  | cons s ss ih =>
    have tailOrder := (List.pairwise_cons.mp order).2
    have tailPrime (t : SieveStep) (ht : t∈ss) := prime t (List.mem_cons_of_mem _ ht)
    have tailScore (t : SieveStep) (ht : t∈ss) := score t (List.mem_cons_of_mem _ ht)
    have tailCap (t : SieveStep) (ht : t∈ss) := cap t (List.mem_cons_of_mem _ ht)
    by_cases cleared : s.clearLower j
    · simp [monomials,cleared] at hxs
    · have form : monomials (s::ss) false j = monomials ss false j ++
          (monomials ss true (j-s.score)).map (s.prime::·) := by simp [monomials,cleared]
      rw [form] at hxs
      rcases List.mem_append.mp hxs with keep | use
      · exact ih tailOrder tailPrime tailScore tailCap keep
      · obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp use
        have htail := upper_power (j:=j-s.score) (d:=ys.prod) tailOrder tailPrime tailScore
          (mem_moduli.mpr ⟨ys,hy,rfl⟩)
        rw [List.prod_cons,mul_pow]
        exact (Nat.mul_le_mul (score s List.mem_cons_self) htail).trans_eq
          (by rw [←pow_add, Nat.add_sub_of_le (cap s List.mem_cons_self)])

private theorem source_mem {L : ℝ} {s : SieveStep} (hs : s∈earlySteps L) :
    s∈DyadicRosserSchedule.schedule noClip 1792 := by
  rw [earlySteps_eq] at hs
  exact (List.mem_filter.mp hs).1

private theorem source_prime {L : ℝ} {s : SieveStep} (hs : s∈earlySteps L) :
    s.prime.Prime := DyadicRosserSchedule.pr (source_mem hs)

private theorem source_cost {L : ℝ} {s : SieveStep} (hs : s∈earlySteps L) :
    s.prime^4≤(2:ℕ)^s.score := by
  have h := (DyadicRosserSchedule.label (source_mem hs)).2.1
  exact (DyadicRosserSchedule.score_iff (source_prime hs).pos).mp h.le

private theorem source_order (L : ℝ) : descending (earlySteps L) := by
  rw [earlySteps_eq]
  have desc := List.pairwise_map.mp (DyadicRosserSchedule.decreasing noClip 1792)
  have ordered := DyadicRosserSchedule.ord noClip 1792
  exact (desc.and ordered).filter _

private theorem moduli_positive {L : ℝ} {d j : ℕ} {side : Bool}
    (hd : d∈moduli (earlySteps L) side j) : 0<d := by
  obtain ⟨xs,hxs,rfl⟩ := mem_moduli.mp hd
  apply List.prod_pos
  intro p hp
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ((monomial_sublist hxs).subset hp)
  exact (source_prime hs).pos

private theorem log_of_power {d j : ℕ} (pos : 0<d) (h : d^4≤(2:ℕ)^j) :
    log (d:ℝ) ≤ (j:ℝ)*(log 2/4) := by
  have dp : 0<(d:ℝ) := Nat.cast_pos.mpr pos
  have hr : (d:ℝ)^4≤(2:ℝ)^j := by exact_mod_cast h
  have logs := log_le_log (pow_pos dp _) hr
  rw [log_pow,log_pow] at logs
  push_cast at logs
  linarith only [logs]

/-- Product cutoff for every accepted ordinary divisor in the six rows. -/
theorem ordinary_modulus_limit {L : ℝ} (hL : 2490≤L) {d : ℕ}
    (hd : d∈ordinaryModuli L) : 0<d ∧ log (d:ℝ)≤(11/20:ℝ)*L := by
  have cp : 0<log 2/4 := div_pos (log_pos (by norm_num)) (by norm_num)
  have lo : 1792≤lowerRank L := by
    apply Nat.le_floor
    apply (le_div_iff₀ cp).mpr
    push_cast
    linarith only [hL,Real.log_two_lt_d9]
  have cap (s : SieveStep) (hs : s∈earlySteps L) : s.score≤lowerRank L :=
    (DyadicRosserSchedule.label (source_mem hs)).2.2.trans lo
  have pos := moduli_positive hd
  refine ⟨pos,(log_of_power pos (lower_power (source_order L)
    (fun _ ↦ source_prime) (fun _ ↦ source_cost) cap hd)).trans ?_⟩
  apply (le_div_iff₀ cp).mp
  exact Nat.floor_le (div_nonneg (by linarith) cp.le)

/-- Both log-level limits for a marked divisor. They give
`p*d ≤ exp((11/20)*L)` and `p^2*d ≤ exp((28/29)*L)`. -/
theorem marked_modulus_limits {L : ℝ} (hL : 0<L) {p d : ℕ}
    (hp : p∈TailA8Upstream.markedPrimes L) (hd : d∈markedModuli L p) :
    0<d ∧ log (p:ℝ)+log (d:ℝ)≤(11/20:ℝ)*L ∧
      2*log (p:ℝ)+log (d:ℝ)≤(28/29:ℝ)*L := by
  obtain ⟨prime,_,high⟩ := TailA8Upstream.mem_markedPrimes.mp hp
  let t := log (p:ℝ)/L
  have hp0 : 0<(p:ℝ) := Nat.cast_pos.mpr prime.pos
  have ht : t<(125/263:ℝ) :=
    (div_lt_iff₀ hL).mpr ((log_lt_iff_lt_exp hp0).mpr high)
  have cp : 0<log 2/4 := div_pos (log_pos (by norm_num)) (by norm_num)
  have limit : 0 ≤ min (11/20-t) (2*(14/29-t)) := le_min (by linarith only [ht]) (by linarith only [ht])
  have rank := (le_div_iff₀ cp).mp (Nat.floor_le (div_nonneg (mul_nonneg limit hL.le) cp.le))
  have pos := moduli_positive hd
  have support := log_of_power pos (upper_power (source_order L)
    (fun _ ↦ source_prime) (fun _ ↦ source_cost) hd)
  have bound : log (d:ℝ) ≤ min (11/20-t) (2*(14/29-t))*L := support.trans rank
  have first := bound.trans (mul_le_mul_of_nonneg_right (min_le_left ..) hL.le)
  have second := bound.trans (mul_le_mul_of_nonneg_right (min_le_right ..) hL.le)
  have scale : t*L=log (p:ℝ) := div_mul_cancel₀ _ hL.ne'
  exact ⟨pos,by linarith only [first,scale],by linarith only [second,scale]⟩

/-- Refined cost of a prime-order comparison at the early A6 heights. -/
theorem early_ordinary_cut_cost {L : ℝ} {J : ℕ} (hL : 2490≤L)
    (cap : J≤⌈zCut L⌉₊+1) : 1.5+log ((J:ℝ)+1)/2≤1.5001+0.062*L := by
  let z := zCut L
  have zp : 0<z := exp_pos _
  have jcap : (J:ℝ)≤(⌈z⌉₊:ℝ)+1 := by exact_mod_cast cap
  have arg : (J:ℝ)+1≤z+3 := by linarith only [jcap,Nat.ceil_lt_add_one zp.le]
  have scale : (300:ℝ)≤(31/250:ℝ)*L := by linarith
  have high := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤300) scale 2
  have expLower := pow_div_factorial_le_exp ((31/250:ℝ)*L) (by linarith) 2
  norm_num [Nat.factorial_succ] at expLower
  have big : 15000≤z := by change _≤exp ((31/250:ℝ)*L); linarith only [high,expLower]
  have tiny : 3/z≤0.0002 := (div_le_iff₀ zp).mpr (by linarith)
  have corr := log_le_sub_one_of_pos (show 0<1+3/z from by positivity)
  have cover := log_le_log (by positivity : 0<(J:ℝ)+1) arg
  have factor : z+3=z*(1+3/z) := by field_simp
  have lz : log z=(31/250:ℝ)*L := log_exp _
  rw [factor,log_mul zp.ne' (by positivity : 1+3/z≠0),lz] at cover
  linarith only [tiny,corr,cover]

/-- The level comparison cost is admissible starting at 2490. -/
theorem early_level_cut_cost {L : ℝ} {J : ℕ} (hL : 2490≤L)
    (cap : J≤lowerRank L+2) :
    1.5+log ((J:ℝ)+1)/2≤FullScore.comparisons L := by
  have d : 0<log 2/4 := by positivity
  have up : (J:ℝ)≤(lowerRank L:ℝ)+2 := by exact_mod_cast cap
  have l : 0≤L := by linarith
  have floor_ := Nat.floor_le (show 0≤(11/20:ℝ)*L/(log 2/4) by positivity)
  have slope : (11/20:ℝ)/(log 2/4)≤3.2 := (div_le_iff₀ d).mpr (by linarith only [log_two_gt_d9])
  have lim := mul_le_mul_of_nonneg_right slope l
  rw [div_mul_eq_mul_div] at lim
  change ((lowerRank L:ℕ):ℝ)≤_ at floor_
  have arg : (J:ℝ)+1≤4*L := by linarith
  unfold FullScore.comparisons
  linarith only [log_le_log (by positivity : 0<(J:ℝ)+1) arg]

/-- Both residual dyadic powers absorb the total possible box count
starting at the first early height. -/
theorem early_residual_power {X : ℝ} (xp : 0<X) (hl : 2490≤log X) {s : ℝ}
    (hs : s≤0.463) : (log X)^2*X^s ≤ X^(14/29:ℝ) := by
  let L := log X
  have lp : 0<L := by dsimp [L];linarith
  have tay := Real.pow_div_factorial_le_exp (0.019*L) (by positivity) 6
  norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.reduceMul,Nat.cast_ofNat] at tay
  rw [show (19/1000:ℝ)=0.019 by norm_num] at tay
  have power := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2490) hl 4
  have gain : 720≤(0.019:ℝ)^6*L^4 := by dsimp [L];linarith only [power]
  have norm : L^2≤exp (0.019*L) := by
    apply le_trans ?_ tay
    apply (le_div_iff₀ (by norm_num)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right gain (sq_nonneg L)]
  change L^2*X^s≤_
  rw [rpow_def_of_pos xp,rpow_def_of_pos xp]
  calc
    _≤exp (0.019*L)*exp (L*s) := mul_le_mul_of_nonneg_right norm (exp_pos _).le
    _≤_ := by
      rw [←exp_add,exp_le_exp]
      change _≤L*(14/29)
      nlinarith only [mul_le_mul_of_nonneg_left hs lp.le,lp]

end

end OppermannP2.TailEarlyActual
