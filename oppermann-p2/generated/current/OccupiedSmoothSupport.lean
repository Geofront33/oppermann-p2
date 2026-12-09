import OccupiedNarrowBandEnergy
import Batteries.Tactic.OpenPrivate

/-! The pivot comparison bounds every ordinary factor of an actual
long column in terms of the area of its occupied dyadic box. -/

namespace OppermannP2.OccupiedSmoothSupport

open Finset Real TentTailCount
open ScoreSievePhysicalAxes ScoreSievePhysicalPackets ScoreSieveScoreGeometry
open ScoreSieveWordMasks (charge_le_of_key_le)
open ScoreSievePhysicalFootprint (eulerCharge rowFactor columnFactor)
open EulerScoreLaw (law delta charge)
open HeadTailKeyFibre (decodedPieces)
open HeadTailDecodedSupport (joined)
open OccupiedSupport (sourceAt row_read word_product joined_ordinary)
open LegendreP2.FullScore (Cell)
open ShiftedActualProjection (witnessedColumnsAt)
open ShiftedTailTransport (tailRowsAt tailColsAt witnessedTailColsAt)
open private long_read_at from ShiftedTailTransport
open private quotient_factors quotient_squarefree mark_dvd from OccupiedNarrowBandEnergy

noncomputable section

private theorem rounded_charge {q : ℕ} (q3 : 3 ≤ q) :
    eulerCharge q ≤ 1.000456 * log (q:ℝ) := by
  have lower : (3:ℝ) ≤ (q:ℝ) := by exact_mod_cast q3
  have logLower := PrefixCrossedConstantsAudit.log_three_lower.trans
    (log_le_log (by norm_num : (0:ℝ)<3) lower)
  have rounded := (ScoreSievePhysicalFootprint.charge_rounding q3).2
  norm_num [delta] at rounded
  linarith only [rounded,logLower]

private theorem rounded_word {xs : List ℕ} (q3 : ∀ q ∈ xs, 3 ≤ q) :
    scoreSum eulerCharge xs ≤ 1.000456 * log (xs.prod:ℝ) := by
  induction xs with
  | nil => simp [scoreSum]
  | cons q rest ih =>
    have head := q3 q (by simp)
    have tail (m : ℕ) (hm : m ∈ rest) := q3 m (by simp [hm])
    have qp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
    have wp : 0 < (rest.prod:ℝ) := by
      exact_mod_cast LegendreP2.NestedGeometry.prod_pos
        (fun m hm => (show 1 ≤ 3 by decide).trans (tail m hm))
    rw [scoreSum_cons,List.prod_cons,Nat.cast_mul,log_mul qp.ne' wp.ne']
    linarith only [rounded_charge head, ih tail]

theorem middle_log {n s p : ℕ} {b : ℝ} {terminal : ℕ → ℤ} {a : MarkedAxes}
    (height : 1 ≤ logReference n) (bhi : b ≤ 0.467)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (inside : a ∈ sourceAt n s b terminal) (middle : p ∈ a.2.2)
    (tail : (decodedPieces a 1).suf ≠ []) :
    log (p:ℝ) ≤ 1.000456*(log ((encode a).1:ℝ)+log ((encode a).2:ℝ))-b*logReference n := by
  have geo := OccupiedBoxGeometry.source_geometry_at height bhi choices inside
  let parts := decodedPieces a 1
  have middleWord : p ∈ parts.mid := by
    change p ∈ primeWord a.2.2
    rwa [←List.mem_toFinset,primeWord_toFinset]
  have ordinary := joined_ordinary geo.1.ordinary
  have primes (q : ℕ) (hq : q ∈ joined a 1) :=
    mem_ordinarySet.mp (ordinary q hq)
  have ordered : (joined a 1).Pairwise (fun q r => eulerCharge r ≤ eulerCharge q) :=
    geo.1.order.imp_of_mem (fun hq hr ord => by
      have scores := charge_le_of_key_le (primes _ hr).1 (primes _ hq).1
        (choices _ (ordinary _ hr)) (choices _ (ordinary _ hq)) ord
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast scores) (by norm_num [delta]))
  have wordBound := rounded_word (fun q hq => (primes q hq).2.1)
  have logs : log (a.1:ℝ)+log ((joined a 1).prod:ℝ) =
      log ((encode a).1:ℝ)+log ((encode a).2:ℝ) := by
    have pp : 0 < a.1 := by
      rcases mem_insert.mp geo.1.mark with one | prime
      · simp [one]
      · exact (ScoreSievePhysical.mem_markedPrimes.mp prime).1.pos
    have rowPos : 0 < (product a.2.1:ℝ) := by exact_mod_cast geo.2.1
    have colPos : 0 < (product a.2.2:ℝ) := by
      have value := geo.2.2.1
      change 0 < a.1 * product a.2.2 at value
      exact_mod_cast (Nat.pos_of_ne_zero (right_ne_zero_of_mul value.ne'))
    have prodEq : (joined a 1).prod = product a.2.1 * product a.2.2 := by
      change ((primeWord a.2.1).take 1 ++ primeWord a.2.2 ++ (primeWord a.2.1).drop 1).prod = _
      have pSplit := congrArg List.prod (List.take_append_drop 1 (primeWord a.2.1))
      rw [List.prod_append,word_product] at pSplit
      simp only [List.prod_append]
      rw [←pSplit,←word_product a.2.2]
      ring
    change _ = log (product a.2.1:ℝ)+log ((a.1*product a.2.2:ℕ):ℝ)
    rw [prodEq,Nat.cast_mul,Nat.cast_mul,log_mul rowPos.ne' colPos.ne',
      log_mul (Nat.cast_ne_zero.mpr pp.ne') colPos.ne']
    ring
  have markNN : 0 ≤ log (a.1:ℝ) := log_natCast_nonneg _
  have sumBound : log (a.1:ℝ)+scoreSum eulerCharge (joined a 1) ≤
      1.000456*(log ((encode a).1:ℝ)+log ((encode a).2:ℝ)) := by
    rw [←logs]
    linarith only [wordBound,markNN]
  have route : HeadTailPhysical.Route (log (a.1:ℝ)) (b*logReference n) parts := geo.1.route
  cases route with
  | long_only _ _ _ hs => exact (tail hs).elim
  | split _ chosen =>
    cases chosen with
    | empty _ _ hs => exact (tail hs).elim
    | head _ _ hs _ => exact (tail hs).elim
    | tail q pivot rest hp hs before _ =>
      have join : q::(parts.mid++pivot::rest) = joined a 1 := by
        have eq := parts.join
        simpa only [joined,hp,hs,List.singleton_append,List.cons_append,List.nil_append] using eq.symm
      have headP := (List.pairwise_cons.mp (join.symm ▸ ordered)).1 p
        (List.mem_append_left _ middleWord)
      have memP : p ∈ joined a 1 := by
        rw [←join]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ middleWord)
      have scoreP := (ScoreSievePhysicalFootprint.charge_rounding (primes p memP).2.1).1
      have restNN : 0 ≤ scoreSum eulerCharge rest := by
        unfold scoreSum
        apply List.sum_nonneg
        intro r hr
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
        unfold eulerCharge
        exact mul_nonneg (by norm_num [delta]) (Nat.cast_nonneg _)
      change eulerCharge q + scoreSum eulerCharge rest <
        log (a.1:ℝ)+scoreSum eulerCharge (joined a 1)-b*logReference n at before
      linarith only [before,headP,scoreP,sumBound,restNN]

theorem witnessed_factor {n c p : ℕ} {b : ℝ} {terminal : ℕ → ℤ} {k : Cell}
    (height : 1 ≤ logReference n) (bhi : b ≤ 0.467) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (hc : c ∈ witnessedTailColsAt n b terminal k false)
    (factor : p ∈ (c/mark n c).primeFactors) :
    p.Prime ∧ Odd p ∧
      log (p:ℝ) ≤ min ((31/250:ℝ)*logReference n)
        (1.000456*((k.1:ℝ)+k.2+2)*log 2-b*logReference n) := by
  have sf := (long_read_at large (mem_inter.mp hc).1).1.2
  have ordinary : p ∈ c.primeFactors ∩ ordinarySet (reference n) := by
    rwa [←quotient_factors n c sf]
  obtain ⟨point,witness,read⟩ := mem_image.mp (mem_inter.mp hc).2
  obtain ⟨pointAt,tailRow⟩ := mem_filter.mp witness
  obtain ⟨hit,loc⟩ := mem_filter.mp pointAt
  obtain ⟨a,origin,rfl⟩ := mem_image.mp hit
  have admit := ScoreSieveShiftedAssembly.admissible_at large (mem_filter.mp origin).1
  have decoded := decode_encode admit (ordinarySet_primes _)
  have colEq := congrArg (fun v : MarkedAxes => v.2.2) decoded
  have middle : p ∈ a.2.2 := by
    change ((encode a).2).primeFactors ∩ ordinarySet (reference n) = a.2.2 at colEq
    rwa [←colEq,read]
  have rowEq := congrArg (fun v : MarkedAxes => v.2.1) decoded
  have suf : (decodedPieces a 1).suf ≠ [] := by
    obtain ⟨q,r,rest,hw⟩ := (mem_filter.mp tailRow).2
    change ((encode a).1).primeFactors = a.2.1 at rowEq
    have eq : primeWord a.2.1 = q::r::rest := by rwa [←rowEq]
    change ((primeWord a.2.1).drop 1) ≠ []
    rw [eq]
    simp
  have geo := OccupiedBoxGeometry.source_geometry_at height bhi choices origin
  have rowIndex := congrArg Prod.snd loc
  have colIndex := congrArg Prod.fst loc
  have log_at {m j : ℕ} (mp : 0 < m) (idx : m.log2 = j) :
      log (m:ℝ) ≤ ((j:ℝ)+1)*log 2 := by
    have r := ((Nat.log2_eq_iff mp.ne').mp idx).2
    have cast : (m:ℝ) ≤ (2:ℝ)^(j+1) := by exact_mod_cast r.le
    simpa only [log_pow,Nat.cast_add,Nat.cast_one] using log_le_log (Nat.cast_pos.mpr mp) cast
  have shortBound := log_at geo.2.1 rowIndex
  have longBound := log_at geo.2.2.1 colIndex
  have main := middle_log height bhi choices origin middle suf
  obtain ⟨prime,_,cut⟩ := mem_ordinarySet.mp (mem_inter.mp ordinary).2
  refine ⟨prime,ordinarySet_odd _ _ (mem_inter.mp ordinary).2,le_min ?_ ?_⟩
  · simpa only [log_exp] using log_le_log (Nat.cast_pos.mpr prime.pos) cut.le
  · have arith : 1.000456*((k.1:ℝ)+k.2+2)*log 2 =
        1.000456*(((k.1:ℝ)+1)*log 2+((k.2:ℝ)+1)*log 2) := by ring
    rw [arith]
    linarith only [main,shortBound,longBound]

#print axioms middle_log
#print axioms witnessed_factor

end
end OppermannP2.OccupiedSmoothSupport
