import ShiftedTailTransport
import Batteries.Tactic.OpenPrivate

namespace OppermannP2.EmptyMiddleInterval1230

open Finset Real
open LegendreP2.FullScore (Cell)
open LegendreP2.NestedWeights (accepted)
open ScoreSievePhysicalAxes ScoreSievePhysicalPackets ScoreSievePhysical
open ScoreSieveShiftedAssembly (capAt accepted_mono)
open ScoreSievePhysicalFootprint (eulerCharge)
open EulerScoreLaw (charge law delta)
open TentTailCount (reference logReference cutoff)
open HeadTailCoefficient (Checks decoded signedAxes)
open ShiftedTailTransport (tailRowsAt tailColsAt headPrime pivotPrime)
open ShiftedActualProjection (coefficientAt long_is_low_at coefficient_of_low_column_at)
open private short_read_at long_read_at from ShiftedTailTransport

noncomputable section

def columns (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) : Finset ℕ :=
  (tailColsAt n 0.4444 terminal k true).filter fun c => columnWord n c = []

theorem mark_eq {n c : ℕ} (cv : columnOK c) (empty : columnWord n c = []) : mark n c = c := by
  have none : c.primeFactors ∩ ordinarySet (reference n) = ∅ := by
    unfold columnWord at empty
    simpa only [Finset.sort_toFinset,List.toFinset_nil] using congrArg List.toFinset empty
  have all : c.primeFactors \ ordinarySet (reference n) = c.primeFactors := by
    ext p
    simp only [mem_sdiff,and_iff_left_iff_imp]
    intro pf op
    have yes := mem_inter.mpr ⟨pf,op⟩
    simpa only [none,notMem_empty] using yes
  unfold mark product
  rw [all]
  exact Nat.prod_primeFactors_of_squarefree cv.2

theorem col_data {n c : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (large : 3 ≤ cutoff n) (hc : c ∈ columns n terminal k) :
    columnOK c ∧ c ∈ allMarks (reference n) ∧ c ∈ Ico (2^k.1) (2*2^k.1) ∧
      Odd c ∧ log (c:ℝ) ≤ 0.4444*logReference n ∧ columnWord n c = [] ∧ mark n c = c := by
  obtain ⟨inside,empty⟩ := mem_filter.mp hc
  obtain ⟨cv,legal,box,odd,_⟩ := long_read_at large inside
  have id := mark_eq cv empty
  have low := long_is_low_at large (mem_filter.mp inside).1
  rw [id] at legal low
  exact ⟨cv,legal,box,odd,low,empty,id⟩

theorem col_marked {n c : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (large : 3 ≤ cutoff n) (li : 0 < k.1) (hc : c ∈ columns n terminal k) :
    c ∈ markedPrimes (logReference n) := by
  have data := col_data large hc
  refine (mem_insert.mp data.2.1).resolve_left ?_
  have mp : 2 ≤ (2:ℕ)^k.1 := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) li
  exact (ne_of_gt (lt_of_lt_of_le (by decide : 1 < 2)
    (mp.trans (mem_Ico.mp data.2.2.1).1)))

private theorem marked_antitone {L : ℝ} (lp : 0 < L) {a b : ℕ} (ap : 0 < a) (ab : a ≤ b) :
    ScoreSieveLevels.marked L b ≤ ScoreSieveLevels.marked L a := by
  have q := div_le_div_of_nonneg_right
    (log_le_log (Nat.cast_pos.mpr ap) (by exact_mod_cast ab : (a:ℝ)≤b)) lp.le
  unfold ScoreSieveLevels.marked ScoreSieveLevels.gridLevel ScoreSieveLevels.markedExponent
  apply Nat.floor_mono
  apply div_le_div_of_nonneg_right _ (by norm_num [delta])
  apply mul_le_mul_of_nonneg_right _ lp.le
  exact min_le_min (sub_le_sub_left q _) (mul_le_mul_of_nonneg_left (sub_le_sub_left q _) (by norm_num))

def rowFilter (n s : ℕ) (terminal : ℕ → ℤ) (d c : ℕ) : Prop :=
  log (c:ℝ) ≤ 0.4444*logReference n ∧
    0.4444*logReference n < log (c:ℝ)+eulerCharge (pivotPrime d) ∧
    accepted (fun l q => l-charge q) (fun l q => terminal q < l)
      ((ScoreSieveLevels.marked (logReference n) c-s:ℕ):ℤ) true (rowWord d)

theorem physical_coeff {n s d c : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (height : 1 ≤ logReference n) (large : 3 ≤ cutoff n) (li : 0 < k.1)
    (choices : ∀ q∈ordinarySet (reference n),∃ w>0,(terminal q,w)∈law q)
    (hd : d∈tailRowsAt n 0.4444 terminal k) (hc : c∈columns n terminal k) :
    coefficientAt n s 0.4444 terminal (d,c) =
      if rowFilter n s terminal d c then
        (-1:ℝ)^d.primeFactors.card*(-markWeight (logReference n) c) else 0 := by
  obtain ⟨cv,legal,_,_,low,empty,mc⟩ := col_data large hc
  obtain ⟨valid,_,_,rest,word⟩ := short_read_at large hd
  have cprime := (mem_markedPrimes.mp (col_marked large li hc)).1
  have markLow : log (mark n c:ℝ) ≤ 0.4444*logReference n := by rw [mc]; exact low
  have head : (decoded n d c).1 = mark n c := rfl
  have noFactors : c.primeFactors ∩ ordinarySet (reference n) = ∅ := by
    unfold columnWord at empty
    simpa only [Finset.sort_toFinset,List.toFinset_nil] using congrArg List.toFinset empty
  have aord : (decoded n d c).2.1 ∪ (decoded n d c).2.2 ⊆ ordinarySet (reference n) := by
    change d.primeFactors ∪ (c.primeFactors ∩ ordinarySet (reference n)) ⊆ _
    rw [noFactors,union_empty]
    exact valid.2.2
  have route :
      HeadTailPhysical.Route (log ((decoded n d c).1:ℝ)) (0.4444*logReference n)
        (HeadTailKeyFibre.decodedPieces (decoded n d c) 1) ↔
      log (c:ℝ) ≤ 0.4444*logReference n ∧
        0.4444*logReference n < log (c:ℝ)+eulerCharge (pivotPrime d) := by
    rw [head,mc]
    change HeadTailPhysical.Route _ _
      (⟨(rowWord d).take 1,columnWord n c,(rowWord d).drop 1,rfl⟩ :
        ScoreSieveScoreGeometry.Pieces ((rowWord d).take 1++columnWord n c++(rowWord d).drop 1)) ↔ _
    rw [word,empty]
    change HeadTailPhysical.Route _ _
      (⟨[headPrime d],[],pivotPrime d::rest,rfl⟩ :
        ScoreSieveScoreGeometry.Pieces ([headPrime d]++[]++pivotPrime d::rest)) ↔ _
    rw [HeadTailPhysical.tail_route_iff]
    simp only [ScoreSieveScoreGeometry.scoreSum_nil,add_zero]
  have read : Checks n s terminal 0.4444 (decoded n d c) ↔ rowFilter n s terminal d c := by
    have join : HeadTailDecodedSupport.joined (decoded n d c) 1 = rowWord d := by
      change (rowWord d).take 1 ++ columnWord n c ++ (rowWord d).drop 1 = _
      rw [empty,List.append_nil,List.take_append_drop]
    have rank :
        accepted (fun l q => l-charge q) (fun l q => terminal q < l)
          (capAt (ScoreSieveLevels.base (logReference n)-s)
            (fun p => ScoreSieveLevels.marked (logReference n) p-s) (decoded n d c).1:ℤ)
          (markChecked (decoded n d c).1) (HeadTailDecodedSupport.joined (decoded n d c) 1) =
        accepted (fun l q => l-charge q) (fun l q => terminal q < l)
          ((ScoreSieveLevels.marked (logReference n) c-s:ℕ):ℤ) true (rowWord d) := by
      rw [head,mc,join]
      simp [capAt,markChecked,cprime.ne_one]
    constructor
    · intro h
      exact ⟨(route.mp h.route).1,(route.mp h.route).2,rank ▸ h.passes⟩
    · intro h
      exact ⟨by rw [head,mc]; exact legal,aord,route.mpr ⟨h.1,h.2.1⟩,rank.symm ▸ h.2.2⟩
  rw [coefficient_of_low_column_at large markLow,
    ShiftedCoefficient.empty_middle_physical_coefficient_at height (by norm_num) large choices valid cv markLow empty,read]
  rw [show signedAxes n d c = (-1:ℝ)^d.primeFactors.card*(-markWeight (logReference n) c) by
    unfold signedAxes
    rw [mc,noFactors,markCoefficient,ite_eq_right cprime.ne_one]
    simp only [card_empty,pow_zero,mul_one]]

theorem row_interval {n s d : ℕ} {terminal : ℕ → ℤ} {I : Finset ℕ}
    (lp : 0 < logReference n) (positive : ∀ c∈I,0<c) :
    ∃ lower upper : ℕ, lower ≤ upper ∧
      ∀ c∈I,rowFilter n s terminal d c ↔ lower ≤ c ∧ c < upper := by
  let S := I.filter (rowFilter n s terminal d)
  by_cases seen : S.Nonempty
  · let l := S.min' seen
    let u := S.max' seen
    have ml : l∈S := min'_mem _ _
    have mu : u∈S := max'_mem _ _
    have l_u := min'_le S u mu
    refine ⟨l,u+1,by omega,?_⟩
    intro c hc
    constructor
    · intro good
      have hit : c∈S := mem_filter.mpr ⟨hc,good⟩
      exact ⟨min'_le S c hit, Nat.lt_succ_of_le (le_max' S c hit)⟩
    · rintro ⟨lc,cu⟩
      have c_u : c ≤ u := by omega
      obtain ⟨li,lv⟩ := mem_filter.mp ml
      obtain ⟨_,uv⟩ := mem_filter.mp mu
      have logOne := log_le_log (Nat.cast_pos.mpr (positive l li)) (by exact_mod_cast lc : (l:ℝ)≤c)
      have logTwo := log_le_log (Nat.cast_pos.mpr (positive c hc)) (by exact_mod_cast c_u : (c:ℝ)≤u)
      have limit := Nat.sub_le_sub_right (marked_antitone lp (positive c hc) c_u) s
      exact ⟨logTwo.trans uv.1,lv.2.1.trans_le (add_le_add_left logOne _),
        accepted_mono (by exact_mod_cast limit) uv.2.2⟩
  · refine ⟨0,0,le_rfl,?_⟩
    intro c hc
    simp only [not_lt_zero, and_false,iff_false]
    exact fun good => seen ⟨c,mem_filter.mpr ⟨hc,good⟩⟩

#print axioms physical_coeff
#print axioms row_interval

end
end OppermannP2.EmptyMiddleInterval1230
