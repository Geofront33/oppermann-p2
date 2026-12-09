import ImprovedInverseMoments
import OccupiedSupport
import Batteries.Tactic.OpenPrivate

/-! Reconstruct only the geometric caps of actual low-mark boxes. The
charged selector and the transfer of tied keys are independent of the
larger analytic height restriction. -/

namespace OppermannP2.OccupiedBoxGeometry

open Finset Real TentTailCount
open ScoreSievePhysicalAxes (acceptedModuli_subset acceptedWords allMarks markCap markChecked
  mem_ordinarySet ordinarySet ordinarySet_primes primeWord primeWord_mem primeWord_toFinset)
open ScoreSieveShiftedAssembly (accepted_mono capAt mem_supportAt moduliAt)
open ScoreSievePhysical (mem_markedPrimes)
open ScoreSievePhysicalFootprint (eulerCharge)
open ScoreSieveScoreGeometry (Envelope Pieces scoreSum scoreSum_append scoreSum_le_budget scoreSum_nil
  envelope_scaledIntCharge)
open ScoreSieveLevels (base marked markedExponent level_bounds)
open ScoreSieveWordMasks (actualKey actual_key_eq map_eq_of_key_eq)
open ScoreSievePhysicalSupport (prefix_budget)
open LegendreP2.NestedWeights (accepted)
open LegendreP2.FullScore (Cell)
open EulerScoreLaw (charge delta law charge_mono)
open TailHeight (height2 height2_log)
open OccupiedSupport (source sourceAt pairs boxes boxesAt word_product log_index_le)
open HeadTailHighMarkSupport (selected)
open private log_prod_bounds from OppermannP2.Analytic.ScoreSievePhysicalFootprint
open private mem_prime_word empty_axis_route from OppermannP2.Analytic.HeadTail.HeadTailDecodedSupportAudit

noncomputable section
open scoped Classical

private theorem mark_gross {X : ℝ} {p : ℕ} (lp : 0 < log X) (hp : p ∈ allMarks X) :
    0 < p ∧ log (p:ℝ)+delta*(markCap X p:ℝ) ≤ 0.55*log X := by
  rcases mem_insert.mp hp with rfl | marked_p
  · refine ⟨by decide,?_⟩
    have lev := (level_bounds (level := (11/20:ℝ)*log X) (by positivity)).2
    simp only [markCap,ite_true,Nat.cast_one,log_one,zero_add]
    change delta*(ScoreSieveLevels.gridLevel ((11/20:ℝ)*log X):ℝ) ≤ 0.55*log X
    rw [mul_comm delta,show (0.55:ℝ)=11/20 by norm_num]
    exact lev
  · have pPos := (mem_markedPrimes.mp marked_p).1.pos
    have tl := log_le_log (exp_pos _) (mem_markedPrimes.mp marked_p).2.1
    have tu := log_le_log (Nat.cast_pos.mpr pPos) (mem_markedPrimes.mp marked_p).2.2.le
    rw [log_exp] at tl tu
    have top : log (p:ℝ)/log X ≤ 125/263 := (div_le_iff₀ lp).mpr tu
    have he : 0 ≤ markedExponent (log (p:ℝ)/log X) := by
      unfold markedExponent
      apply le_min <;> norm_num <;> linarith only [top]
    have lev := (level_bounds (mul_nonneg he lp.le)).2
    have cap : markedExponent (log (p:ℝ)/log X)*log X ≤ 0.55*log X-log (p:ℝ) := by
      unfold markedExponent
      have hi := mul_le_mul_of_nonneg_right
        (min_le_left ((11/20:ℝ)-log (p:ℝ)/log X) (2*((14/29:ℝ)-log (p:ℝ)/log X))) lp.le
      rw [sub_mul,div_mul_cancel₀ _ lp.ne'] at hi
      exact hi.trans_eq (by ring)
    have out := lev.trans cap
    refine ⟨pPos,?_⟩
    rw [markCap,ite_eq_right (mem_markedPrimes.mp marked_p).1.ne_one]
    change (marked (log X) p:ℝ)*delta ≤ _ at out
    linarith only [out]

private theorem unchecked_charge {X : ℝ} {q : ℕ} (height : 1 ≤ log X)
    (q3 : 3 ≤ q) (cut : (q:ℝ) ≤ exp ((31/250:ℝ)*log X)) :
    2*charge q < (base (log X):ℤ) := by
  have lp : 0 < log X := by linarith only [height]
  have qp : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
  have qlog := log_le_log qp cut
  rw [log_exp] at qlog
  have rounded := (ScoreSievePhysicalFootprint.charge_rounding q3).2
  have lower := (level_bounds (level := (11/20:ℝ)*log X) (by positivity)).1
  change (11/20:ℝ)*log X-delta < (base (log X):ℝ)*delta at lower
  have δ0 : 0 < delta := by norm_num [delta]
  have nice : 2*(charge q:ℝ) < (base (log X):ℝ) := by
    apply lt_of_mul_lt_mul_right _ δ0.le
    change delta*(charge q:ℝ) ≤ _ at rounded
    norm_num [delta] at rounded lower ⊢
    linarith only [rounded,lower,qlog,height]
  exact_mod_cast nice

private theorem word_envelope {X : ℝ} {terminal : ℕ → ℤ} {p : ℕ} {xs : List ℕ}
    (height : 1 ≤ log X)
    (ord : xs.Pairwise fun a b => charge b ≤ charge a)
    (ordinary : ∀ q ∈ xs, q ∈ ordinarySet X)
    (choices : ∀ q ∈ ordinarySet X, ∃ w > 0,(terminal q,w) ∈ law q)
    (ok : accepted (fun l q => l-charge q) (fun l q => terminal q < l)
      (markCap X p:ℤ) (markChecked p) xs) :
    Envelope eulerCharge (delta*(markCap X p:ℝ)) xs := by
  have nonneg (q : ℕ) (_ : q ∈ xs) : 0 ≤ charge q := Int.natCast_nonneg _
  have cubic (q : ℕ) (hq : q ∈ xs) : 3*charge q ≤ terminal q := by
    obtain ⟨w,hw,hmem⟩ := choices q (ordinary q hq)
    exact EulerScoreLaw.terminal_support (mem_ordinarySet.mp (ordinary q hq)).2.1 hmem hw
  have first (q : ℕ) (qs : List ℕ) (shape : xs = q::qs) (unchecked : markChecked p = false) :
      2*charge q < (markCap X p:ℤ) := by
    have p1 : p=1 := by simpa [markChecked] using unchecked
    have hq : q ∈ xs := shape.symm ▸ List.mem_cons_self
    obtain ⟨_,q3,cut⟩ := mem_ordinarySet.mp (ordinary q hq)
    rw [show markCap X p = base (log X) by simp [markCap,p1]]
    exact unchecked_charge height q3 cut.le
  exact envelope_scaledIntCharge (by norm_num [delta]) (prefix_budget ord nonneg cubic first ok)

/-- The same selected support has its exact decoded route and the three
logarithmic size caps as soon as the rounded charge is usable. -/
theorem source_geometry_at {n s : ℕ} {terminal : ℕ → ℤ} {a : ScoreSievePhysicalAxes.MarkedAxes} {b : ℝ}
    (Lp : 1 ≤ logReference n) (bhi : b ≤ 0.467)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (inside : a ∈ sourceAt n s b terminal) :
    HeadTailDecodedSupport.Local n s terminal b a ∧
    0 < (ScoreSievePhysicalAxes.encode a).1 ∧ 0 < (ScoreSievePhysicalAxes.encode a).2 ∧
    log ((ScoreSievePhysicalAxes.encode a).1:ℝ) ≤ (3*(0.55-b)/2)*logReference n ∧
    log ((ScoreSievePhysicalAxes.encode a).2:ℝ) ≤ b*logReference n ∧
    log ((ScoreSievePhysicalAxes.encode a).1:ℝ)+log ((ScoreSievePhysicalAxes.encode a).2:ℝ) ≤
      0.55*logReference n := by
  let X := reference n
  let L := logReference n
  let p := a.1
  let d := a.2.1 ∪ a.2.2
  let xs := primeWord d
  let budget := delta*(markCap X p:ℝ)
  have l0 : 0 < L := by linarith only [Lp]
  obtain ⟨supported,low⟩ := mem_filter.mp inside
  have markFit : log (p:ℝ) ≤ b*L := le_of_not_gt low
  obtain ⟨hp,hd,ha⟩ := mem_supportAt.mp supported
  have hAccepted : d ∈ ScoreSievePhysicalAxes.acceptedModuli X terminal
      (markCap X p-s) (markChecked p) := by
    have cap : capAt (base L-s) (fun q => marked L q-s) p = markCap X p-s := by
      by_cases p1 : p=1 <;> simp only [capAt,markCap,p1,L,X,ite_true,ite_false]
    change d ∈ ScoreSievePhysicalAxes.acceptedModuli X terminal
      (capAt (base L-s) (fun q => marked L q-s) p) (markChecked p) at hd
    rw [cap] at hd
    exact hd
  have inD (q : ℕ) (hq : q ∈ xs) : q ∈ d := mem_prime_word.mp hq
  have ordinary : d ⊆ ordinarySet X := acceptedModuli_subset hAccepted
  have same_word := primeWord_mem hAccepted
  have accept := (mem_filter.mp same_word).2
  have restored := accepted_mono (large := (markCap X p:ℤ))
    (by exact_mod_cast Nat.sub_le (markCap X p) s) accept
  have descending : xs.Pairwise (· ≥ ·) := pairwise_sort _ _
  have order : xs.Pairwise (fun p q => charge q ≤ charge p) :=
    descending.imp (fun h => charge_mono h)
  have env := word_envelope Lp order (fun q hq => ordinary (inD q hq)) choices restored
  have nonnegative (q : ℕ) (_ : q ∈ xs) : 0 ≤ eulerCharge q := by
    change 0 ≤ delta*(charge q:ℝ)
    unfold charge
    positivity
  have qBound (q : ℕ) (hq : q ∈ xs) : eulerCharge q ≤ (31/250:ℝ)*L+delta := by
    have hOrd := mem_ordinarySet.mp (ordinary (inD q hq))
    have qLog := log_le_log (Nat.cast_pos.mpr hOrd.1.pos) hOrd.2.2.le
    rw [log_exp] at qLog
    have rounded := (ScoreSievePhysicalFootprint.charge_rounding hOrd.2.1).2
    exact rounded.trans (add_le_add qLog le_rfl)
  obtain ⟨pp,gross⟩ := mark_gross l0 hp
  have budget0 : 0 ≤ budget := by unfold budget; positivity
  have total := scoreSum_le_budget budget0 nonnegative env
  have route :
      ∃ v : Pieces xs, HeadTailPhysical.Route (log (p:ℝ)) (b*L) v ∧
        log (p:ℝ)+scoreSum eulerCharge v.mid ≤ b*L ∧
        v.rowScore eulerCharge ≤ (3*(0.55-b)/2)*L := by
    have room : (31/250:ℝ)+delta ≤ 3*(0.55-b)/2 := by
      norm_num [delta]
      linarith only [bhi]
    by_cases free : log (p:ℝ)+scoreSum eulerCharge xs ≤ b*L
    · let v : Pieces xs := ⟨[],xs,[],by simp⟩
      have nonneg : 0 ≤ (3*(0.55-b)/2)*L :=
        mul_nonneg (le_trans (by norm_num [delta]) room) l0.le
      exact ⟨v,.long_only free rfl rfl rfl,free,by simpa [v,Pieces.rowScore] using nonneg⟩
    · obtain ⟨v,read,col,short,_⟩ := HeadTailSelector.select budget0
        (by positivity : 0 ≤ (31/250:ℝ)*L+delta) markFit gross
        (order.imp (fun h => mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by norm_num [delta])
          : ∀ {p q : ℕ}, charge q ≤ charge p → eulerCharge q ≤ eulerCharge p)) nonnegative qBound env
      refine ⟨v,.split (lt_of_not_ge free) read,col,short.trans ?_⟩
      apply max_le
      · have grid := mul_le_mul_of_nonneg_left (show 1 ≤ L from Lp) (by norm_num : 0 ≤ delta)
        calc
          (31/250:ℝ)*L+delta ≤ (31/250:ℝ)*L+delta*L :=
            add_le_add le_rfl (by simpa only [mul_one] using grid)
          _ = ((31/250:ℝ)+delta)*L := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right room l0.le
      · change 3*((0.55:ℝ)*L-b*L)/2 ≤ (3*(0.55-b)/2)*L
        exact le_of_eq (by ring)
  obtain ⟨v,read,col,short⟩ := route
  obtain ⟨keyRow,keyCol⟩ := HeadTailKeyFibre.words choices supported markFit v read
  have localData : HeadTailDecodedSupport.Local n s terminal b a := by
    have coprime := (ScoreSieveWordMasks.mem_axes.mp ha).2.1
    have words := HeadTailKeyFibre.joined_word choices supported markFit v read
    have stop := HeadTailKeyFibre.decoded_route choices supported markFit v read
    have checked := HeadTailKeyFibre.accepted_joined choices supported markFit v read
    have headSize : v.pre.length = 1 ∨ v.pre ++ v.suf = [] := by
      cases read with
      | long_only _ h _ t => exact Or.inr (by simp [h,t])
      | split _ chosen =>
        cases chosen with
        | empty _ h t => exact Or.inr (by simp [h,t])
        | head _ h _ _ => exact Or.inl (by simp [h])
        | tail _ _ _ h _ _ _ => exact Or.inl (by simp [h])
    rcases headSize with size | empty
    · simp only [size] at words checked
      rw [size] at stop
      exact ⟨hp,ordinary,coprime,(HeadTailDecodedSupport.key_word choices ordinary coprime).mpr words,
        stop,checked⟩
    · have emptyAxis := List.map_eq_nil_iff.mp (by simpa only [empty,List.map_nil] using keyRow)
      refine ⟨hp,ordinary,coprime,(HeadTailDecodedSupport.key_word choices ordinary coprime).mpr ?_,?_,?_⟩
      · simpa only [HeadTailDecodedSupport.joined,emptyAxis,List.take_nil,List.drop_nil] using words
      · exact empty_axis_route emptyAxis stop
      · simpa only [HeadTailDecodedSupport.joined,emptyAxis,List.take_nil,List.drop_nil] using checked
  have rowD (q : ℕ) (hq : q ∈ primeWord a.2.1) : q ∈ d := mem_union_left _ (mem_prime_word.mp hq)
  have colD (q : ℕ) (hq : q ∈ primeWord a.2.2) : q ∈ d := mem_union_right _ (mem_prime_word.mp hq)
  have midD (q : ℕ) (hq : q ∈ v.mid) : q ∈ d := inD q (by rw [v.join]; simp [hq])
  have preSufD (q : ℕ) (hq : q ∈ v.pre++v.suf) : q ∈ d := by
    apply inD
    rw [v.join]
    rcases List.mem_append.mp hq with a | b <;> simp [*]
  have charges {x y : List ℕ} (xD : ∀ q ∈ x,q ∈ d) (yD : ∀ q ∈ y,q ∈ d)
      (keys : x.map (actualKey terminal) = y.map (actualKey terminal)) :
      scoreSum eulerCharge x = scoreSum eulerCharge y := by
    apply congrArg List.sum
    apply map_eq_of_key_eq keys
    intro a ha b hb eq
    have aO := ordinary (xD a ha)
    have bO := ordinary (yD b hb)
    have same := Prod.mk.inj ((actual_key_eq (ordinarySet_primes X a aO)
      (ordinarySet_primes X b bO) (choices a aO) (choices b bO)).mp eq)
    change delta*(charge a:ℝ) = delta*(charge b:ℝ)
    rw [same.1]
  have rscore := charges rowD preSufD keyRow
  have cscore := charges colD midD keyCol
  have rlog := (log_prod_bounds (fun q hq => (mem_ordinarySet.mp (ordinary (rowD q hq))).2.1)).1
  have clog := (log_prod_bounds (fun q hq => (mem_ordinarySet.mp (ordinary (colD q hq))).2.1)).1
  rw [word_product,rscore,scoreSum_append] at rlog
  rw [word_product,cscore] at clog
  have rpos := ScoreSievePhysicalAxes.product_pos
    (fun q hq => ordinarySet_primes X q (ordinary (mem_union_left _ hq)))
  have cpos := ScoreSievePhysicalAxes.product_pos
    (fun q hq => ordinarySet_primes X q (ordinary (mem_union_right _ hq)))
  have pR : (0:ℝ) < p := by exact_mod_cast pp
  have cR : (0:ℝ) < ScoreSievePhysicalAxes.product a.2.2 := by exact_mod_cast cpos
  refine ⟨localData,rpos,Nat.mul_pos pp cpos,?_,?_,?_⟩
  · exact rlog.trans short
  · change log (((p*ScoreSievePhysicalAxes.product a.2.2):ℕ):ℝ) ≤ _
    rw [Nat.cast_mul,log_mul pR.ne' cR.ne']
    exact (add_le_add le_rfl clog).trans col
  · change log (ScoreSievePhysicalAxes.product a.2.1:ℝ)+
      log (((p*ScoreSievePhysicalAxes.product a.2.2):ℕ):ℝ) ≤ _
    rw [Nat.cast_mul,log_mul pR.ne' cR.ne']
    have balance := congrArg (scoreSum eulerCharge) v.join
    simp only [scoreSum_append] at balance
    change log (p:ℝ)+budget ≤ 0.55*L at gross
    change log (ScoreSievePhysicalAxes.product a.2.1:ℝ) +
      (log (p:ℝ)+log (ScoreSievePhysicalAxes.product a.2.2:ℝ)) ≤ 0.55*L
    linarith only [rlog,clog,total,gross,balance]

theorem source_geometry {n s : ℕ} {terminal : ℕ → ℤ} {a : ScoreSievePhysicalAxes.MarkedAxes}
    (Lp : 1 ≤ logReference n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (inside : a ∈ source n s terminal) :
    HeadTailDecodedSupport.Local n s terminal 0.4459 a ∧
    0 < (ScoreSievePhysicalAxes.encode a).1 ∧ 0 < (ScoreSievePhysicalAxes.encode a).2 ∧
    log ((ScoreSievePhysicalAxes.encode a).1:ℝ) ≤ 0.15615*logReference n ∧
    log ((ScoreSievePhysicalAxes.encode a).2:ℝ) ≤ 0.4459*logReference n ∧
    log ((ScoreSievePhysicalAxes.encode a).1:ℝ)+log ((ScoreSievePhysicalAxes.encode a).2:ℝ) ≤
      0.55*logReference n := by
  simpa only [OccupiedSupport.longFraction,show (3*(0.55-0.4459)/2:ℝ)=0.15615 by norm_num]
    using source_geometry_at Lp (b:=OccupiedSupport.longFraction) (by norm_num) choices inside

theorem box_bounds_at {n s : ℕ} {terminal : ℕ → ℤ} {k : Cell} {b : ℝ}
    (Lp : 1 ≤ logReference n) (bhi : b ≤ 0.467)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (hit : k ∈ boxesAt n s b terminal) :
    (k.1:ℝ) ≤ b*height2 n ∧ (k.2:ℝ) ≤ (3*(0.55-b)/2)*height2 n ∧
      (k.1:ℝ)+k.2 ≤ 0.55*height2 n := by
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hit
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
  obtain ⟨_,a0,b0,short,long,area⟩ := source_geometry_at Lp bhi choices ha
  have first := log_index_le a0
  have second := log_index_le b0
  have log2p : 0 < log (2:ℝ) := log_pos (by norm_num)
  refine ⟨?_,?_,?_⟩ <;> apply le_of_mul_le_mul_of_pos_right _ log2p
  · rw [mul_assoc,height2_log]
    exact second.trans long
  · rw [mul_assoc,height2_log]
    exact first.trans short
  · rw [add_mul,mul_assoc,height2_log]
    linarith only [first,second,area]

theorem box_bounds {n s : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (Lp : 1 ≤ logReference n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (hit : k ∈ boxes n s terminal) :
    (k.1:ℝ) ≤ 0.4459*height2 n ∧ (k.2:ℝ) ≤ 0.15615*height2 n ∧
      (k.1:ℝ)+k.2 ≤ 0.55*height2 n := by
  simpa only [OccupiedSupport.longFraction,show (3*(0.55-0.4459)/2:ℝ)=0.15615 by norm_num]
    using box_bounds_at Lp (b:=OccupiedSupport.longFraction) (by norm_num) choices hit

/-- The new inverse bound on any subset of the actual shifted occupied
boxes on the entire binary-height ray. -/
theorem occupied_sum_on_ray {n s : ℕ} {terminal : ℕ → ℤ} {T : Finset Cell}
    {rho : Cell → ℝ} {r : ℝ} (xp : 0 < reference n) (height : 1398 ≤ height2 n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (covered : T ⊆ boxes n s terminal)
    (rad : (0.4949:ℝ)*PrefixCrossedMomentsAudit.dyad (height2 n/2) ≤ r)
    (rho0 : ∀ k ∈ T, 0 ≤ rho k) (unit : ∀ k ∈ T, rho k ≤ 1) :
    (∑ k ∈ T, ImprovedIdentityInverse.normalizedPrice (2^k.1) (2^k.2) (reference n) r (rho k)) ≤
      0.000000000001/logReference n := by
  have Lp : 1 ≤ logReference n := by
    rw [← height2_log n]
    have p := log_pos (by norm_num : (1:ℝ) < 2)
    have lower := mul_le_mul_of_nonneg_right height p.le
    linarith only [log_two_gt_d9,lower]
  apply ImprovedInverseMoments.sum_on_ray xp height rad rho0 unit
  · exact fun k hk => (box_bounds Lp choices (covered hk)).2.2
  · exact fun k hk => (box_bounds Lp choices (covered hk)).2.1

#print axioms source_geometry
#print axioms source_geometry_at
#print axioms box_bounds
#print axioms box_bounds_at
#print axioms occupied_sum_on_ray

end
end OppermannP2.OccupiedBoxGeometry
