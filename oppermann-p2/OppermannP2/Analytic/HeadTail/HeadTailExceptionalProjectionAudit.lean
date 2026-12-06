import OppermannP2.Analytic.HeadTail.HeadTailExceptionalAudit

/-! The singleton branch is a row-local projection of the exact low box. -/
namespace OppermannP2.HeadTailExceptional

open Real Finset TentTailCount
open HeadTailActualBox (coefficient index points shortCoordinates longCoordinates)
open HeadTailLowFootprint (height2 pairs)
open ScoreSievePhysicalAxes (ordinarySet)
open ScoreSieveCoprime (dividedAxis mem_dividedAxis)
open EulerScoreLaw (law)
open LegendreP2.FullScore (Cell)
open PrefixCrossedMomentsAudit (dyad G)
open private height2_log from OppermannP2.Analytic.HeadTail.HeadTailLowFootprintAudit
open private geometric_from_top from OppermannP2.Analytic.HeadTail.HeadTailDiagonalAudit
open scoped Classical

noncomputable section

/-- Zero-shift singleton rows, with the column projection unchanged. -/
def headShortCoordinates (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) : Finset ℕ :=
  (shortCoordinates n terminal k).filter Nat.Prime

theorem head_short_word {n : ℕ} {terminal : ℕ → ℤ} {k : Cell} {m : ℕ}
    (hm : m∈headShortCoordinates n terminal k) : ScoreSievePhysicalPackets.rowWord m=[m] := by
  obtain ⟨short,prime⟩ := mem_filter.mp hm
  obtain ⟨x,hit,rfl⟩ := mem_image.mp short
  exact head_word (mem_filter.mpr ⟨hit,prime⟩ : x∈headPoints n 0 terminal k)

/-- A nontrivial common divisor of a singleton short row is the row prime
itself. Its quotient rectangle therefore has only the unit short coordinate. -/
theorem divided_head_short {n e : ℕ} {terminal : ℕ → ℤ} {k : Cell} (large : 1 < e) :
    dividedAxis (headShortCoordinates n terminal k) e =
      if e∈headShortCoordinates n terminal k then {1} else ∅ := by
  classical
  ext a
  have ep : 0<e := by omega
  rw [mem_dividedAxis ep]
  constructor
  · intro hit
    have prime := (mem_filter.mp hit).2
    have div := (Nat.dvd_prime_two_le prime (by omega : 2≤e)).mp (dvd_mul_right e a)
    have a1 : a=1 := Nat.eq_of_mul_eq_mul_left ep (by simpa using div.symm)
    subst a
    have member : e∈headShortCoordinates n terminal k := by simpa using hit
    simp [member]
  · intro hit
    split_ifs at hit with member
    · have a1 := mem_singleton.mp hit
      simpa [a1] using member
    · simp at hit

theorem head_short_height {n : ℕ} {terminal : ℕ → ℤ} {k : Cell} {m : ℕ}
    (cut : 3 ≤ cutoff n) (hm : m∈headShortCoordinates n terminal k) : (k.2:ℝ) ≤ 0.124*height2 n := by
  obtain ⟨short,prime⟩ := mem_filter.mp hm
  obtain ⟨x,hit,rfl⟩ := mem_image.mp short
  have p := head_log_bound cut (mem_filter.mpr ⟨hit,prime⟩ : x∈headPoints n 0 terminal k)
  have lo := (ScoreSievePhysicalFootprint.log2_box prime.pos).1
  have logLower : (x.1.log2:ℝ)*log 2 ≤ log (x.1:ℝ) := by
    rw [←log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast lo)
  have hk : x.1.log2=k.2 := congrArg Prod.snd (mem_filter.mp hit).2
  rw [hk] at logLower
  apply le_of_mul_le_mul_of_pos_right _ (log_pos (by norm_num : (1:ℝ)<2))
  rw [mul_assoc,height2_log]
  exact logLower.trans p

/-- The actual singleton contribution on its zero-shift Cartesian projection. -/
theorem head_on_projections (n A B s : ℕ) (terminal : ℕ → ℤ) (k : Cell) :
    headContribution n A B s terminal k =
      ∑ m∈headShortCoordinates n terminal k,∑ c∈longCoordinates n terminal k,
        coefficient n s terminal (m,c)*ScoreSieveOddTent.discrepancy (B-A) A (m*c) := by
  let r := headShortCoordinates n terminal k
  let t := longCoordinates n terminal k
  let pay (x : Cell) := coefficient n s terminal x*ScoreSieveOddTent.discrepancy (B-A) A (x.1*x.2)
  have sub : headPoints n s terminal k ⊆ r ×ˢ t := by
    intro x hx
    obtain ⟨hit,prime⟩ := mem_filter.mp hx
    obtain ⟨phys,idx⟩ := mem_filter.mp hit
    have zero : x∈points n 0 terminal k := mem_filter.mpr
      ⟨HeadTailLowFootprint.pairs_antitone n terminal (Nat.zero_le s) phys,idx⟩
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem Prod.fst zero,prime⟩,mem_image_of_mem _ zero⟩
  change (∑ x∈headPoints n s terminal k,pay x) = ∑ m∈r,∑ c∈t,pay (m,c)
  rw [←sum_product]
  apply sum_subset sub
  intro x hx outside
  obtain ⟨hr,ht⟩ := mem_product.mp hx
  obtain ⟨rowHit,prime⟩ := mem_filter.mp hr
  obtain ⟨p,hp,pEq⟩ := mem_image.mp rowHit
  obtain ⟨q,hq,qEq⟩ := mem_image.mp ht
  have idx : index x=k := by
    apply Prod.ext
    · simpa [index,←qEq] using congrArg Prod.fst (mem_filter.mp hq).2
    · simpa [index,←pEq] using congrArg Prod.snd (mem_filter.mp hp).2
  have zero : x ∉ pairs n s terminal := fun h => outside (mem_filter.mpr ⟨mem_filter.mpr ⟨h,idx⟩,prime⟩)
  simp [pay,coefficient,zero]

/-- Both off-diagonal singleton moments share the same physical caps.
The positive rate pair is `(1/2,1/2)` and the inverse pair `(5/4,1/4)`. -/
theorem head_opposite_moments {n : ℕ} {terminal : ℕ → ℤ} (T : Finset Cell)
    (cut : 3 ≤ cutoff n) (xp : 0<reference n) (height : 1000 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (occupied : ∀ k∈T, k∈HeadTailLowFootprint.boxes n 0 terminal ∧
      (headShortCoordinates n terminal k).Nonempty)
    {rho : Cell → ℝ} (unit : ∀ k∈T,rho k≤1) {a t : ℝ} (ap : 0<a) (tp : 0<t) :
    (∑ k∈T,rho k*dyad (a*k.1+(a+t)*k.2)) ≤
      dyad ((a*0.55+t*0.124)*height2 n)*G a*G t := by
  let N := 0.124*height2 n
  have shortCap (j : ℕ) (hj : j∈T.image Prod.snd) : (j:ℝ) ≤ N := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    obtain ⟨m,hm⟩ := (occupied k hk).2
    exact head_short_height cut hm
  have short : (∑ j∈T.image Prod.snd,(1:ℝ)*dyad (-t*(N-j))) ≤ G t := by
    have sum := geometric_from_top (T.image Prod.snd) tp (c:=-t*N) (v:=0)
      (fun j hj => by nlinarith only [mul_le_mul_of_nonneg_left (shortCap j hj) tp.le])
    simpa only [one_mul,show ∀ j : ℕ, -t*(N-j)=t*j+(-t*N) by intro j; ring,
      show dyad 0=1 by norm_num [dyad],mul_one] using sum
  have area (k : Cell) (hk : k∈T) : (k.1:ℝ)+k.2≤0.55*height2 n := by
    have shape := (HeadTailLowFootprint.box_bounds xp height choices (occupied k hk).1).2.2
    norm_num [ScoreSieveDyadicBudget.gross] at shape ⊢
    exact shape
  have est := HeadTailWindowMoment.mixed_from_short T (profile:=fun _=>1) ap area
    unit (fun _ _=>zero_le_one) short
  rw [show a*(0.55*height2 n)+t*N=(a*0.55+t*0.124)*height2 n by unfold N; ring] at est
  exact est

#print axioms head_short_height
#print axioms divided_head_short
#print axioms head_on_projections
#print axioms head_opposite_moments

end
end OppermannP2.HeadTailExceptional
