import OccupiedSmoothSupport

/-! The first two ordinary factors of a retained marked column determine
the analytic support of the residual quotient. The mark and the second
checked position must be read from the same witnessed sieve word. -/

namespace OppermannP2.NearMarkedPeel1000

open Finset Real TentTailCount
open LegendreP2.FullScore (Cell)
open LegendreP2.NestedWeights (accepted)
open EulerScoreLaw (law charge delta)
open ScoreSievePhysicalAxes
open ScoreSievePhysicalPackets (mark columnWord)
open ScoreSievePhysicalFootprint (eulerCharge charge_rounding)
open ScoreSieveShiftedAssembly (capAt)
open ScoreSieveLevels (base marked)
open ScoreSieveWordMasks (charge_le_of_key_le)
open OccupiedSupport (joined_ordinary)
open HeadTailDecodedSupport (joined)
open ShiftedTailTransport (witnessedTailColsAt)
open private mark_gross from OccupiedBoxGeometry
open private long_read_at from ShiftedTailTransport
open private quotient_factors quotient_squarefree mark_dvd from OccupiedNarrowBandEnergy
open scoped Classical

noncomputable section

theorem rank_two_budget {X : ℝ} {p h q₁ q₂ cap : ℕ} {rest : List ℕ}
    {terminal : ℕ → ℤ}
    (budget : log (p : ℝ)+delta*(cap : ℝ) ≤ 0.55*log X)
    (choices : ∀ q ∈ ordinarySet X, ∃ w > 0, (terminal q,w) ∈ law q)
    (first : q₁ ∈ ordinarySet X) (second : q₂ ∈ ordinarySet X)
    (sort : charge q₁ ≤ charge h)
    (passed : accepted (fun l q => l-charge q) (fun l q => terminal q < l)
      (cap : ℤ) true (h::q₁::q₂::rest)) :
    log (p : ℝ)+2*log (q₁ : ℝ)+3*log (q₂ : ℝ) ≤ 0.55*log X := by
  obtain ⟨w, hw, entry⟩ := choices q₂ second
  have cubic := EulerScoreLaw.terminal_support (mem_ordinarySet.mp second).2.1 entry hw
  have check : terminal q₂ < (cap : ℤ)-charge h-charge q₁ := passed.2.2.1 rfl
  have sum : 2*charge q₁+3*charge q₂ ≤ (cap : ℤ) :=
    by linarith only [check,cubic,sort]
  have cast : 2*(charge q₁ : ℝ)+3*(charge q₂ : ℝ) ≤ (cap : ℝ) := by exact_mod_cast sum
  have scaled := mul_le_mul_of_nonneg_left cast (by norm_num : 0 ≤ delta)
  have a := (charge_rounding (mem_ordinarySet.mp first).2.1).1
  have b := (charge_rounding (mem_ordinarySet.mp second).2.1).1
  change log (q₁ : ℝ) ≤ delta*(charge q₁ : ℝ) at a
  change log (q₂ : ℝ) ≤ delta*(charge q₂ : ℝ) at b
  norm_num [delta] at budget a b scaled
  linarith only [budget,scaled,a,b]

/-- A witnessed column has an actual admissible short row at zero shift.
The analytic bound refers to that witness, with any equal keys left in
their decoded order. -/
theorem witnessed_column_rank_two {n c q₁ q₂ : ℕ} {b : ℝ} {rest : List ℕ}
    {terminal : ℕ → ℤ} {k : Cell}
    (height : 1 ≤ logReference n) (bhi : b ≤ 0.467) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (column : c ∈ witnessedTailColsAt n b terminal k false)
    (tagged : mark n c ≠ 1) (word : columnWord n c = q₁::q₂::rest) :
    log (mark n c : ℝ)+2*log (q₁ : ℝ)+3*log (q₂ : ℝ) ≤ 0.55*logReference n := by
  obtain ⟨point,witness,read⟩ := mem_image.mp (mem_inter.mp column).2
  obtain ⟨pointAt,tailRow⟩ := mem_filter.mp witness
  obtain ⟨hit,_⟩ := mem_filter.mp pointAt
  obtain ⟨a,origin,rfl⟩ := mem_image.mp hit
  have admit := ScoreSieveShiftedAssembly.admissible_at large (mem_filter.mp origin).1
  have decoded := decode_encode admit (ordinarySet_primes _)
  have rowSet := congrArg (fun v : MarkedAxes => v.2.1) decoded
  have colSet := congrArg (fun v : MarkedAxes => v.2.2) decoded
  have tagSet := congrArg Prod.fst decoded
  change ((encode a).1).primeFactors = a.2.1 at rowSet
  change ((encode a).2).primeFactors ∩ ordinarySet (reference n) = a.2.2 at colSet
  change mark n (encode a).2 = a.1 at tagSet
  rw [read] at colSet tagSet
  have taggedA : a.1 ≠ 1 := tagSet ▸ tagged
  have midWord : primeWord a.2.2 = q₁::q₂::rest := by
    rw [←colSet]
    exact word
  obtain ⟨h,pivot,suffix,rowWord⟩ := (mem_filter.mp tailRow).2
  have shortWord : primeWord a.2.1 = h::pivot::suffix := by rwa [←rowSet]
  have joinedRead : joined a 1 = h::q₁::q₂::(rest++pivot::suffix) := by
    simp [joined,shortWord,midWord]
  have geo := (OccupiedBoxGeometry.source_geometry_at height bhi choices origin).1
  have ordinary := joined_ordinary geo.ordinary
  have sorted : (joined a 1).Pairwise (fun q r => charge r ≤ charge q) :=
    geo.order.imp_of_mem (fun hq hr ordered =>
      charge_le_of_key_le (mem_ordinarySet.mp (ordinary _ hr)).1
        (mem_ordinarySet.mp (ordinary _ hq)).1
        (choices _ (ordinary _ hr)) (choices _ (ordinary _ hq)) ordered)
  rw [joinedRead] at sorted
  have pre : charge q₁ ≤ charge h := (List.pairwise_cons.mp sorted).1 q₁ (by simp)
  have first : q₁ ∈ ordinarySet (reference n) := ordinary _ (by simp [joinedRead])
  have second : q₂ ∈ ordinarySet (reference n) := ordinary _ (by simp [joinedRead])
  obtain ⟨_,budget⟩ := mark_gross (by linarith only [height]) geo.mark
  have passes := geo.passes
  have readCap :
      capAt (base (logReference n)-0) (fun p => marked (logReference n) p-0) a.1 =
        markCap (reference n) a.1 := by
    simp [capAt,markCap,taggedA,logReference]
  rw [readCap, show markChecked a.1 = true by simp [markChecked,taggedA], joinedRead] at passes
  rw [tagSet]
  exact rank_two_budget budget choices first second pre passes

/-- Every ordinary factor after the leading one inherits the common
logarithmic cap of the second factor. -/
theorem residual_factor_cap {n c q₁ q₂ q : ℕ} {b markFloor lower : ℝ}
    {rest : List ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (height : 1 ≤ logReference n) (bhi : b ≤ 0.467) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (column : c ∈ witnessedTailColsAt n b terminal k false)
    (tagged : mark n c ≠ 1) (word : columnWord n c = q₁::q₂::rest)
    (factor : q ∈ q₂::rest) (tagLow : markFloor*logReference n ≤ log (mark n c : ℝ))
    (leadLow : lower*logReference n ≤ log (q₁ : ℝ)) :
    log (q : ℝ) ≤ ((0.55-markFloor-2*lower)/3)*logReference n := by
  have bound := witnessed_column_rank_two height bhi large choices column tagged word
  have sorted : (columnWord n c).Pairwise (· ≥ ·) := Finset.pairwise_sort _ _
  rw [word] at sorted
  have order : q ≤ q₂ := by
    rcases List.mem_cons.mp factor with rfl | later
    · exact le_rfl
    · exact (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 q later
  have mem : q ∈ columnWord n c := by
    rw [word]
    exact List.mem_cons_of_mem _ factor
  have qp := (mem_ordinarySet.mp (ScoreSievePhysicalPackets.mem_col_word.mp mem).2).1.pos
  have logOrder := log_le_log (Nat.cast_pos.mpr qp) (show (q : ℝ) ≤ q₂ by exact_mod_cast order)
  linarith only [bound,tagLow,leadLow,logOrder]

private theorem prime_mem_of_dvd_prod {q : ℕ} (prime : q.Prime)
    (ps : List ℕ) (primes : ∀ p ∈ ps, p.Prime) (divides : q ∣ ps.prod) : q ∈ ps := by
  induction ps with
  | nil =>
    exact (prime.ne_one (Nat.dvd_one.mp divides)).elim
  | cons p ps ih =>
    have pPrime := primes p (by simp)
    rcases prime.dvd_mul.mp divides with hp | tail
    · exact List.mem_cons.mpr
        (Or.inl (((Nat.dvd_prime pPrime).mp hp).resolve_left prime.ne_one))
    · exact List.mem_cons_of_mem _ (ih (fun r hr => primes r (List.mem_cons_of_mem _ hr)) tail)

/-- Peeling off the largest prime is an exact integer operation on the
ordinary quotient. Its remaining factors retain the order of the
physical word, including the empty residual quotient. -/
theorem witnessed_peel {n c q : ℕ} {b : ℝ} {tail : List ℕ}
    {terminal : ℕ → ℤ} {k : Cell}
    (large : 3 ≤ cutoff n) (column : c ∈ witnessedTailColsAt n b terminal k false)
    (word : columnWord n c = q::tail) :
    let u := c/mark n c
    let v := u/q
    q.Prime ∧ q*v = u ∧ Odd v ∧ Squarefree v ∧
      (∀ p ∈ v.primeFactors, p ∈ tail) := by
  intro u v
  have data := long_read_at large (mem_inter.mp column).1
  have square : Squarefree u := quotient_squarefree n c data.1.2
  have prod : (columnWord n c).prod = u := by
    change (primeWord (c.primeFactors ∩ ordinarySet (reference n))).prod = u
    rw [← quotient_factors n c data.1.2]
    exact (OccupiedSupport.word_product _).trans (Nat.prod_primeFactors_of_squarefree square)
  rw [word,List.prod_cons] at prod
  have prime (p : ℕ) (hp : p ∈ columnWord n c) : p.Prime :=
    (mem_ordinarySet.mp (ScoreSievePhysicalPackets.mem_col_word.mp hp).2).1
  have qp := prime q (by simp [word])
  have tailRead : v = tail.prod := by
    unfold v
    rw [←prod, Nat.mul_div_cancel_left _ qp.pos]
  have wholeOdd : Odd c := data.2.2.2.1
  have markRead : mark n c*u = c := Nat.mul_div_cancel' (mark_dvd n c data.1.2)
  have uOdd : Odd u := (Nat.odd_mul.mp (markRead ▸ wholeOdd)).2
  have remOdd : Odd tail.prod := (Nat.odd_mul.mp (prod ▸ uOdd)).2
  have remSquare : Squarefree tail.prod := square.squarefree_of_dvd (dvd_of_mul_left_eq _ prod)
  rw [tailRead]
  refine ⟨qp,prod,remOdd,remSquare,?_⟩
  intro p hp
  have pData := Nat.mem_primeFactors.mp hp
  exact prime_mem_of_dvd_prod pData.1 tail
    (fun r hr => prime r (by rw [word]; exact List.mem_cons_of_mem _ hr)) pData.2.1

theorem witnessed_peel_support {n c q₁ q₂ : ℕ} {b markFloor lower : ℝ}
    {rest : List ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (height : 1 ≤ logReference n) (bhi : b ≤ 0.467) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (column : c ∈ witnessedTailColsAt n b terminal k false)
    (tagged : mark n c ≠ 1) (word : columnWord n c = q₁::q₂::rest)
    (tagLow : markFloor*logReference n ≤ log (mark n c : ℝ))
    (leadLow : lower*logReference n ≤ log (q₁ : ℝ)) :
    let u := c/mark n c
    let v := u/q₁
    Squarefree v ∧ Odd v ∧
      ∀ q ∈ v.primeFactors, q.Prime ∧ Odd q ∧
        (q : ℝ) ≤ exp (((0.55-markFloor-2*lower)/3)*logReference n) := by
  obtain ⟨_,_,odd,square,factors⟩ := witnessed_peel large column word
  refine ⟨square,odd,?_⟩
  intro q hq
  obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hq
  have cap := residual_factor_cap height bhi large choices column tagged word (factors q hq) tagLow leadLow
  have oddDvd : Odd q := by
    obtain ⟨v, eq⟩ := dvd
    rw [eq] at odd
    exact (Nat.odd_mul.mp odd).1
  exact ⟨prime,oddDvd,(log_le_log_iff (Nat.cast_pos.mpr prime.pos) (exp_pos _)).mp
    (by simpa only [log_exp] using cap)⟩

#print axioms rank_two_budget
#print axioms witnessed_column_rank_two
#print axioms residual_factor_cap
#print axioms witnessed_peel_support

end
end OppermannP2.NearMarkedPeel1000
