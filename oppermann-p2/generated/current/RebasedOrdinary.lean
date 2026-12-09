import RebasedWheelSeed

/-! The table horizon and the certified rank cap are independent.
Ordinary updates can therefore run on the enlarged left strip using the
existing prime-group enclosures. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebased

open Finset LegendreP2 FiniteSieve
open BlockSieve (divisor coeff)
open Greaves (GroupCertificate softFactor)
open HalfJoint (width hardMass signed signed_eq_hard)
open HalfGreaves.Recurrence (multiples layer softMass hardWeight hardWeight_nonneg weighted_truncation)
open SieveMass (halfInterval)
open private product_score from LegendreP2.FiniteSieve
open private hardWeight_union from OppermannP2.HalfGreavesHard
open private boundedTerm from LegendreP2.GreavesGroups

noncomputable section

theorem Cell.previous {reference lower d s : ℕ} {P B : Finset ℕ}
    (cell : Cell reference lower (P∪B) d s) : Cell reference lower P d s :=
  ⟨cell.modulus_pos,cell.live,cell.starts,cell.score,fun p hp => cell.coprime p (mem_union_left _ hp)⟩

theorem Cell.product {reference lower d s Q cap j : ℕ} {P B U : Finset ℕ} {g : Group}
    (cell : Cell reference lower P d s) (disjoint : Disjoint P B)
    (primes : ∀ p∈P,p.Prime) (cert : GroupCertificate Q cap B g 1)
    (subset : U∈B.powersetCard j) (fits : s+j*g.score≤reference+511) :
    Cell reference lower P (d*divisor U) (s+j*g.score) := by
  obtain ⟨contained,cardinality⟩ := mem_powersetCard.mp subset
  have pos : 0<divisor U := prod_pos (fun p hp => (cert.primes p (contained hp)).pos)
  have score := product_score cert.scored contained
  rw [cardinality] at score
  refine ⟨Nat.mul_pos cell.modulus_pos pos,fits,cell.starts.trans (Nat.le_add_right ..),?_,?_⟩
  · rw [show s+j*g.score-(reference-lower)=(s-(reference-lower))+j*g.score by
      have start := cell.starts
      omega, mul_pow, pow_add]
    exact Nat.mul_le_mul cell.score score
  · intro p hp
    refine Nat.coprime_mul_iff_left.mpr ⟨cell.coprime p hp,?_⟩
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    exact (Nat.coprime_primes (cert.primes q (contained hq)) (primes p hp)).mpr
      (fun eq => disjoint_left.mp disjoint hp (eq ▸ contained hq))

abbrev OrdinarySound (Q n A reference lower : ℕ) (P : Finset ℕ) (before : Table) :=
  ∀ {d s}, Cell reference lower P d s →
    hardMass Q n A d P ≤ (before.pos s:ℝ) ∧ -hardMass Q n A d P ≤ (before.neg s:ℝ)

private theorem signed_sound {Q n A reference lower d s : ℕ} {P : Finset ℕ} {before : Table}
    (available : OrdinarySound Q n A reference lower P before)
    (cell : Cell reference lower P d s) (u : Bool) :
    signed Q n A d (hardWeight n A P) u ≤ before.atSign u s := by
  rw [signed_eq_hard]
  cases u
  · simpa only [sign,Bool.false_eq_true,ite_false,neg_one_mul,Table.atSign,hardMass] using
      (available cell).2
  · simpa only [sign,ite_true,one_mul,Table.atSign,hardMass] using (available cell).1

private theorem layer_bound {Q n A reference lower d s i cap : ℕ} {P B : Finset ℕ}
    {g : Group} {before : Table} (cert : GroupCertificate Q cap B g 1)
    (available : OrdinarySound Q n A reference lower P before)
    (cell : Cell reference lower P d s) (fits : s+i*g.score≤reference+511)
    (primes : ∀ p∈P,p.Prime) (disjoint : Disjoint P B) (u : Bool) :
    (Q:ℝ)*((d:ℝ)/width n)*(sign u*layer (halfInterval n A) d B i (hardWeight n A P)) ≤
      coeff B i*(before.atSign u (s+i*g.score):ℝ) := by
  classical
  unfold layer coeff
  rw [sum_mul,mul_sum,mul_sum]
  apply sum_le_sum
  intro U hU
  have child := cell.product disjoint primes cert hU fits
  obtain ⟨sub,_⟩ := mem_powersetCard.mp hU
  have positive : 0<divisor U := prod_pos (fun p hp => (cert.primes p (sub hp)).pos)
  have posReal : 0<(divisor U:ℝ) := by exact_mod_cast positive
  have price := signed_sound available child u
  unfold signed at price
  rw [Nat.cast_mul] at price
  rw [inv_mul_eq_div,le_div_iff₀ posReal]
  convert price using 1
  simp only [divisor]
  ring

private theorem candidate_sound {Q n A reference lower d s j cap : ℕ} {P B : Finset ℕ}
    {g : Group} {before : Table} (cert : GroupCertificate Q cap B g 1) (scale : 0<Q)
    (available : OrdinarySound Q n A reference lower P before)
    (cell : Cell reference lower (P∪B) d s) (fits : s+j*g.score≤reference+511)
    (certified : j*g.score≤cap) (primes : ∀p∈P,p.Prime) (disjoint : Disjoint P B)
    (u : Bool) (legalRank : legal u j g.size) :
    signed Q n A d (hardWeight n A (P∪B)) u ≤ candidate Q before g u s j := by
  have parity : u=decide (Even j) ∨ B.card≤j := by
    rcases legalRank with parity | full
    · exact Or.inl parity
    · subst j
      exact Or.inr (cert.full certified)
  have head := weighted_truncation (halfInterval n A) (width n) (by positivity)
    d j B (hardWeight n A P) (hardWeight_nonneg n A P) (α:=1) (by norm_num) (by norm_num)
    cert.primes (fun p hp => cell.coprime p (mem_union_right _ hp)) u parity
  simp_rw [←hardWeight_union] at head
  unfold signed
  rw [show (Q:ℝ)*(d/width n)*(sign u*multiples (halfInterval n A) d (hardWeight n A (P∪B))) =
      (Q:ℝ)*(sign u*softMass (halfInterval n A) (width n) d (hardWeight n A (P∪B))) by
    unfold softMass; ring]
  apply le_trans (mul_le_mul_of_nonneg_left head (Nat.cast_nonneg _))
  rw [←mul_assoc,mul_sum,candidate,Int.cast_sum]
  apply sum_le_sum
  intro i hi
  have il : i≤j := by simpa only [mem_range,Nat.lt_succ_iff] using hi
  have order : i*g.score≤j*g.score := Nat.mul_le_mul_right _ il
  have layerPrice := layer_bound cert available cell.previous
    ((Nat.add_le_add_left order _).trans fits) primes disjoint (FiniteSieve.flip u i)
  simp only [one_pow,mul_one]
  by_cases zero : i=0
  · subst i
    simpa [FiniteSieve.flip,coeff,divisor] using layerPrice
  · rw [ite_eq_right zero]
    have rounded := boundedTerm cert scale (before.atSign (FiniteSieve.flip u i) (s+i*g.score))
      i (order.trans certified)
    exact layerPrice.trans (by simpa only [one_pow,one_mul] using rounded)

private def cappedLane (Q reference cap : ℕ) (g : Group) (before : Table) (u : Bool) (s : ℕ) : ℤ :=
  if g.size=0 then before.atSign u s else
    (scan Q g before u s (min g.size (min ((reference+511-s)/g.score) (cap/g.score)))).2

def cappedStep (Q reference cap : ℕ) (g : Group) (before : Table) : Table :=
  ⟨cappedLane Q reference cap g before true,cappedLane Q reference cap g before false⟩

private theorem capped_atSign (Q reference cap : ℕ) (g : Group) (before : Table) (u : Bool) (s : ℕ) :
    (cappedStep Q reference cap g before).atSign u s = cappedLane Q reference cap g before u s := by
  cases u <;> rfl

/-- Every scan reads to its right, so a rebase preserves the entire old
suffix at every stage. Only the left extension needs new state evidence. -/
theorem capped_step_suffix {Q reference cap shift : ℕ} {g : Group} {before enlarged : Table}
    (suffix : ∀ u s, enlarged.atSign u (s+shift) = before.atSign u s)
    (u : Bool) (s : ℕ) :
    (cappedStep Q (reference+shift) cap g enlarged).atSign u (s+shift) =
      (cappedStep Q reference cap g before).atSign u s := by
  have scans (j : ℕ) : scan Q g enlarged u (s+shift) j = scan Q g before u s j := by
    induction j with
    | zero =>
      cases u
      · have agree : enlarged.neg (s+shift) = before.neg s := suffix false s
        simp only [scan,Table.atSign,Bool.false_eq_true,ite_false,agree]
      · have agree : enlarged.pos (s+shift) = before.pos s := suffix true s
        simp only [scan,Table.atSign,ite_true,agree]
    | succ j ih =>
      simp only [scan,ih]
      rw [show s+shift+(j+1)*g.score = (s+(j+1)*g.score)+shift by omega,suffix]
  simp only [capped_atSign,cappedLane]
  rw [show reference+shift+511-(s+shift)=reference+511-s by omega]
  split_ifs
  · exact suffix u s
  · rw [scans]

/-- A larger address table needs only the coefficient ranks actually read.
Even and odd truncations remain valid with the common rank cap. -/
theorem capped_step_sound {Q n A reference lower cap : ℕ} {P B : Finset ℕ}
    {g : Group} {before : Table} (scale : 0<Q) (cert : GroupCertificate Q cap B g 1)
    (disjoint : Disjoint P B) (primes : ∀p∈P,p.Prime)
    (available : OrdinarySound Q n A reference lower P before) :
    OrdinarySound Q n A reference lower (P∪B) (cappedStep Q reference cap g before) := by
  intro d s cell
  have bound (u : Bool) :
      signed Q n A d (hardWeight n A (P∪B)) u ≤ (cappedStep Q reference cap g before).atSign u s := by
    have empty (zero : g.size=0) : B=∅ := by
      have card := cert.full (by simp [zero])
      exact card_eq_zero.mp (by omega)
    have out (j : ℕ) (fit : s+j*g.score≤reference+511) (rank : j*g.score≤cap) :
        signed Q n A d (hardWeight n A (P∪B)) u ≤ ((scan Q g before u s j).2:ℝ) := by
      induction j with
      | zero =>
        cases u
        · simp only [signed,sign,Bool.false_eq_true,ite_false,neg_mul,one_mul,scan,Int.cast_zero]
          unfold multiples
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
            (neg_nonpos.mpr (sum_nonneg fun m _ => by
              split_ifs <;> first | exact hardWeight_nonneg .. | exact le_rfl))
        · simpa [scan,candidate,Table.atSign] using
            candidate_sound cert scale available cell fit rank primes disjoint true (Or.inl (by decide))
      | succ j ih =>
        have prior : s+j*g.score≤reference+511 := by rw [Nat.succ_mul] at fit; omega
        have priorRank : j*g.score≤cap := by rw [Nat.succ_mul] at rank; omega
        change _ ≤ ((if legal u (j+1) g.size then min _ _ else _ : ℤ):ℝ)
        split_ifs with good
        · rw [Int.cast_min]
          refine le_min (ih prior priorRank) ?_
          have acc (k : ℕ) : (scan Q g before u s k).1 = candidate Q before g u s k := by
            induction k with
            | zero => simp [scan,candidate]
            | succ k ih => simp [scan,candidate,sum_range_succ,ih,candidate]
          change _ ≤ ((scan Q g before u s (j+1)).1:ℝ)
          rw [acc]
          exact candidate_sound cert scale available cell fit rank primes disjoint u good
        · exact ih prior priorRank
    rw [capped_atSign]
    unfold cappedLane
    split_ifs with zero
    · have old := signed_sound available cell.previous u
      simpa only [empty zero,union_empty] using old
    · let j := min g.size (min ((reference+511-s)/g.score) (cap/g.score))
      have room : j*g.score≤reference+511-s := (Nat.le_div_iff_mul_le cert.score_pos).mp
        ((min_le_right _ _).trans (min_le_left _ _))
      have rank : j*g.score≤cap := (Nat.le_div_iff_mul_le cert.score_pos).mp
        ((min_le_right _ _).trans (min_le_right _ _))
      exact out j (by have live := cell.live; omega) rank
  have lower := bound false
  rw [signed_eq_hard] at lower
  exact ⟨by simpa only [hardMass,Table.atSign,ite_true] using bound true,
    by simpa only [hardMass,sign,Bool.false_eq_true,ite_false,neg_one_mul,Table.atSign] using lower⟩

#print axioms capped_step_sound
#print axioms capped_step_suffix

end
end OppermannP2.HalfTerminalQuadratic.Rebased
