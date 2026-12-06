import OppermannP2.Analytic.HeadTail.HeadTailDecodedSupportAudit
import OppermannP2.Analytic.HeadTail.HeadTailHighMarkSupportAudit
import OppermannP2.Analytic.HeadTail.HeadTailLowPartitionAudit
import OppermannP2.Analytic.HeadTail.HeadTailWindowRectangleAudit
import OppermannP2.Analytic.ScoreSieveWordMasksCoefficients

/-! Actual low-mark shifted supports have the same narrow two-prime
cover as the real short-axis moment. This is proved on the decoded
row with the mark and its column unchanged. -/
namespace OppermannP2.HeadTailLowFootprint

open Finset Real TentTailCount
open ScoreSievePhysicalAxes ScoreSievePhysical ScoreSieveShiftedAssembly
open ScoreSieveWordMasks ScoreSieveScoreGeometry
open ScoreSievePhysicalFootprint (eulerCharge ValidLevel rowFactor columnFactor accepted_envelope)
open ScoreSieveCoprime (dividedAxis quotientBase)
open ScoreSieveDyadicBudget (gross)
open LegendreP2.DyadicPrimeMass (Theta4)
open LegendreP2.FullScore (Cell)
open LegendreP2.NestedWeights (accepted)
open HeadTailPairDensity (PairSupport primeBand pair_from_route_of_row_order)
open HeadTailKeyFibre (decodedPieces)
open HeadTailDecodedSupport (joined Local)
open HeadTailWindowMoment (shortCap bandLow bandHigh lowerEdge windowMoment)
open EulerScoreLaw (charge delta law)
open PrefixCrossedMomentsAudit (dyad G)
open private level_geometry log_prod_bounds from OppermannP2.Analytic.ScoreSievePhysicalFootprint

noncomputable section
open scoped Classical

abbrev longFraction : ℝ := 0.4459

abbrev gap : ℝ := gross-longFraction

def height2 (n : ℕ) : ℝ := logReference n / log 2

def source (n s : ℕ) (terminal : ℕ → ℤ) : Finset MarkedAxes :=
  (HeadTailHighMarkSupport.selected n s terminal).filter
    (fun a => ¬ HeadTailHighMarkSupport.High (reference n) a.1)

def pairs (n s : ℕ) (terminal : ℕ → ℤ) : Finset Cell :=
  physicalSupport (source n s terminal)

/-- The indexing convention here is long first, short second. Physical
support remains in its original short, long order. -/
def boxes (n s : ℕ) (terminal : ℕ → ℤ) : Finset Cell :=
  (pairs n s terminal).image (fun k => (k.2.log2,k.1.log2))

theorem boxes_at_zero (n : ℕ) (terminal : ℕ → ℤ) :
    boxes n 0 terminal = HeadTailLowPartition.boxes n terminal := by
  unfold boxes pairs physicalSupport HeadTailLowPartition.boxes
  rw [Finset.image_image]
  rfl

def shortAxis (n s : ℕ) (terminal : ℕ → ℤ) (j : ℕ) : Finset ℕ :=
  ((pairs n s terminal).filter (fun k => k.1.log2=j)).image Prod.fst

private theorem word_product (d : Finset ℕ) : (primeWord d).prod=product d := by
  have eq : ∏ q∈(primeWord d).toFinset,id q = ((primeWord d).map id).prod :=
    List.prod_toFinset id (sort_nodup d (· ≥ ·))
  simpa only [primeWord_toFinset,List.map_id,id_eq,product] using eq.symm

private theorem joined_ordinary {n : ℕ} {a : MarkedAxes}
    (h : a.2.1 ∪ a.2.2 ⊆ ordinarySet (reference n)) :
    ∀ q∈joined a 1,q∈ordinarySet (reference n) := by
  intro q hq
  apply h
  have word (d : Finset ℕ) (hq : q∈primeWord d) : q∈d := by
    rw [←primeWord_toFinset d]
    exact List.mem_toFinset.mpr hq
  simp only [joined,List.mem_append] at hq
  rcases hq with ⟨r | m⟩ | t
  · exact mem_union_left _ (word _ (List.mem_of_mem_take r))
  · exact mem_union_right _ (word _ m)
  · exact mem_union_left _ (word _ (List.mem_of_mem_drop t))

private theorem row_read (a : MarkedAxes) :
    rowFactor (decodedPieces a 1)=product a.2.1 := by
  rw [←word_product]
  unfold rowFactor
  change ((primeWord a.2.1).take 1).prod*((primeWord a.2.1).drop 1).prod=_
  rw [←List.prod_append,List.take_append_drop]

private theorem col_read (a : MarkedAxes) :
    columnFactor (decodedPieces a 1) a.1=a.1*product a.2.2 := by
  change a.1*(primeWord a.2.2).prod=_
  rw [word_product]

private theorem row_order (a : MarkedAxes) :
    ((decodedPieces a 1).pre++(decodedPieces a 1).suf).Pairwise (· > ·) := by
  change ((primeWord a.2.1).take 1++(primeWord a.2.1).drop 1).Pairwise (· > ·)
  rw [List.take_append_drop]
  exact ((Finset.pairwise_sort a.2.1 (· ≥ ·)).and (sort_nodup a.2.1 (· ≥ ·))).imp
    (fun h => lt_of_le_of_ne h.1 h.2.symm)

theorem source_local {n s : ℕ} {terminal : ℕ → ℤ} {a : MarkedAxes}
    (xp : 0 < reference n) (height : 1000 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (inside : a∈source n s terminal) : Local n s terminal longFraction a := by
  obtain ⟨selected,low⟩ := (mem_filter.mp inside)
  have mark : log (a.1:ℝ) ≤ longFraction*logReference n := le_of_not_gt low
  exact (HeadTailDecodedSupport.support_iff_local xp height choices mark).mp selected

/-- Shifted acceptance implies the unshifted quadratic envelope, even
if equal keys place a middle prime before a larger physical pivot. -/
theorem local_envelope {n s : ℕ} {terminal : ℕ → ℤ} {a : MarkedAxes}
    (height : 1000 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (loc : Local n s terminal longFraction a) :
    let B := delta*(markCap (reference n) a.1:ℝ)
    0 < a.1 ∧ 0 ≤ B ∧ log (a.1:ℝ)+B ≤ gross*logReference n ∧
      Envelope eulerCharge B (joined a 1) := by
  have v := levelAt ⟨height,choices⟩ loc.mark
  have cap : capAt (ScoreSieveLevels.base (logReference n)-s)
      (fun p => ScoreSieveLevels.marked (logReference n) p-s) a.1 =
      markCap (reference n) a.1-s := by
    by_cases unit : a.1=1 <;> simp [capAt,markCap,unit,logReference]
  have accept := loc.passes
  rw [cap] at accept
  have restored := accepted_mono
    (by exact_mod_cast Nat.sub_le (markCap (reference n) a.1) s :
      ((markCap (reference n) a.1-s:ℕ):ℤ) ≤ (markCap (reference n) a.1:ℤ)) accept
  have ordinary := joined_ordinary loc.ordinary
  have order : (joined a 1).Pairwise (fun p q => charge q ≤ charge p) :=
    loc.order.imp_of_mem (fun hp hq pq =>
      charge_le_of_key_le (ordinarySet_primes _ _ (ordinary _ hq))
        (ordinarySet_primes _ _ (ordinary _ hp)) (choices _ (ordinary _ hq)) (choices _ (ordinary _ hp)) pq)
  have env := accepted_envelope height v.valid v.base_mode
    (fun q hq => List.mem_toFinset.mp (ordinary q hq))
    (fun q hq => choices q (ordinary q hq)) order restored
  obtain ⟨pos,_,_,cost,_⟩ := level_geometry height v.valid
  exact ⟨pos,(by positivity),cost,env⟩

theorem pair_above_cutoff {n s : ℕ} {terminal : ℕ → ℤ} {a : MarkedAxes} {N : ℝ}
    (xp : 0 < reference n) (height : 1000 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (inside : a∈source n s terminal)
    (top : exp ((31/250:ℝ)*logReference n) < N) (within : N ≤ (product a.2.1:ℝ)) :
    let d := gap*logReference n
    let F := 3*d/2-log N
    let P := primeBand (d/2-F-delta) (d/2+F)
    ∃ q∈P,∃ r∈P,q≠r ∧ q*r∣product a.2.1 := by
  have loc := source_local xp height choices inside
  obtain ⟨_,b0,bfit,env⟩ := local_envelope height choices loc
  have primes (p : ℕ) (hp : p∈joined a 1) :
      p.Prime ∧ 3≤p ∧ (p:ℝ) ≤ exp ((31/250:ℝ)*logReference n) := by
    obtain ⟨a,b,c⟩ := mem_ordinarySet.mp (joined_ordinary loc.ordinary p hp)
    exact ⟨a,b,c.le⟩
  have lo : 1 ≤ exp ((31/250:ℝ)*logReference n) := by
    rw [← exp_zero]
    apply exp_le_exp.mpr
    linarith only [height]
  have pair := pair_from_route_of_row_order (decodedPieces a 1) lo top
    (by simpa only [row_read] using within) (row_order a) primes b0 bfit env loc.route
  dsimp only at pair ⊢
  rw [row_read] at pair
  have key : gap*logReference n=gross*logReference n-longFraction*logReference n := by
    unfold gap
    ring
  rwa [key]


private theorem log_dyad_nat (j : ℕ) : log ((2^j:ℕ):ℝ) = (j:ℝ)*log 2 := by
  push_cast
  exact log_pow _ _

private theorem height2_log (n : ℕ) : height2 n*log 2 = logReference n := by
  unfold height2
  exact div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ) < 2)).ne'

private theorem height2_pos {n : ℕ} (height : 1000 ≤ logReference n) : 0 < height2 n :=
  div_pos (by linarith only [height]) (log_pos (by norm_num))

private theorem pair_near_top {n s j : ℕ} {terminal : ℕ → ℤ} {a : MarkedAxes} {sigma : ℝ}
    (xp : 0 < reference n) (height : 1000 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (inside : a∈source n s terminal) (sigma_cap : sigma < 3*gap/2-31/250)
    (near : shortCap gap (height2 n)-j ≤ sigma*height2 n)
    (lower : 2^j ≤ product a.2.1) :
    ∃ q∈primeBand (bandLow gap (height2 n) delta j) (bandHigh gap (height2 n) j),
      ∃ p∈primeBand (bandLow gap (height2 n) delta j) (bandHigh gap (height2 n) j),
        q≠p ∧ q*p∣product a.2.1 := by
  let L := logReference n
  let h := height2 n
  have logp : 0 < log (2:ℝ) := log_pos (by norm_num)
  have lEq : h*log 2=L := height2_log n
  have low : (31/250:ℝ)*h < (j:ℝ) := by
    have e := mul_lt_mul_of_pos_right sigma_cap (height2_pos height)
    dsimp only [shortCap] at near
    change shortCap gap h-(j:ℝ) ≤ sigma*h at near
    unfold shortCap at near
    linarith only [near,e]
  have cut : exp ((31/250:ℝ)*logReference n) < ((2^j:ℕ):ℝ) := by
    apply (lt_log_iff_exp_lt (Nat.cast_pos.mpr (by positivity : 0 < (2:ℕ)^j))).mp
    rw [log_dyad_nat,←height2_log n]
    simpa only [mul_assoc] using mul_lt_mul_of_pos_right low logp
  have got := pair_above_cutoff xp height choices inside cut (by exact_mod_cast lower)
  dsimp only at got
  have lo : (gap*L)/2-(3*(gap*L)/2-log ((2^j:ℕ):ℝ))-delta =
      bandLow gap h delta j := by rw [log_dyad_nat,←lEq]; unfold bandLow shortCap; ring
  have hi : (gap*L)/2+(3*(gap*L)/2-log ((2^j:ℕ):ℝ)) =
      bandHigh gap h j := by rw [log_dyad_nat,←lEq]; unfold bandHigh shortCap; ring
  change ∃ q∈primeBand ((gap*L)/2-(3*(gap*L)/2-log ((2^j:ℕ):ℝ))-delta)
      ((gap*L)/2+(3*(gap*L)/2-log ((2^j:ℕ):ℝ))),
    ∃ p∈primeBand ((gap*L)/2-(3*(gap*L)/2-log ((2^j:ℕ):ℝ))-delta)
      ((gap*L)/2+(3*(gap*L)/2-log ((2^j:ℕ):ℝ))),q≠p ∧ q*p∣product a.2.1 at got
  simpa only [lo,hi] using got

private theorem encoded_pos {n s : ℕ} {terminal : ℕ → ℤ} {a : MarkedAxes}
    (xp : 0 < reference n) (height : 1000 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (inside : a∈source n s terminal) : 0 < (encode a).1 ∧ 0 < (encode a).2 := by
  have loc := source_local xp height choices inside
  obtain ⟨mp,_,_,_⟩ := local_envelope height choices loc
  exact ⟨product_pos (fun p hp => ordinarySet_primes _ p (loc.ordinary (mem_union_left _ hp))),
    Nat.mul_pos mp (product_pos (fun p hp => ordinarySet_primes _ p (loc.ordinary (mem_union_right _ hp))))⟩

theorem short_axis_box {n s : ℕ} {terminal : ℕ → ℤ} (j : ℕ)
    (xp : 0 < reference n) (height : 1000 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p) :
    shortAxis n s terminal j⊆Ico (2^j) (2*(2^j)) := by
  intro m hm
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
  obtain ⟨inPairs,eq⟩ := mem_filter.mp hk
  obtain ⟨a,ha,rfl⟩ := mem_image.mp inPairs
  have pos := (encoded_pos xp height choices ha).1
  obtain ⟨left,right⟩ := (Nat.log2_eq_iff pos.ne').mp eq
  exact mem_Ico.mpr ⟨left,by simpa only [pow_succ,Nat.mul_comm] using right⟩

/-- The near-top projection of the original accepted low-mark support
is covered by two distinct primes in its actual score band. -/
theorem short_axis_pairs {n s j : ℕ} {terminal : ℕ → ℤ} {sigma : ℝ}
    (xp : 0 < reference n) (height : 1000 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (sigma_cap : sigma < 3*gap/2-31/250)
    (near : shortCap gap (height2 n)-j ≤ sigma*height2 n) :
    PairSupport (primeBand (bandLow gap (height2 n) delta j) (bandHigh gap (height2 n) j))
      (shortAxis n s terminal j) := by
  intro m hm
  have left := (mem_Ico.mp (short_axis_box j xp height choices hm)).1
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
  obtain ⟨a,ha,rfl⟩ := mem_image.mp (mem_filter.mp hk).1
  exact pair_near_top xp height choices ha sigma_cap near left

/-- All occupied short axes in the top strip retain both compulsory
primes after division below one strip-wide threshold. -/
theorem folded_short_axis_pairs {n s j e : ℕ} {terminal : ℕ → ℤ} {sigma : ℝ}
    (xp : 0 < reference n) (height : 1000 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (sigma_cap : sigma < 3*gap/2-31/250)
    (near : shortCap gap (height2 n)-j ≤ sigma*height2 n)
    (ep : 0 < e) (fold : (e:ℝ) < exp (lowerEdge gap sigma (height2 n) delta))
    {axis : Finset ℕ} (occupied : axis ⊆ shortAxis n s terminal j) :
    let P := primeBand (bandLow gap (height2 n) delta j) (bandHigh gap (height2 n) j)
    ((dividedAxis axis e).card:ℝ) ≤ (quotientBase (2^j) e:ℝ) * HeadTailPairDensity.mass P^2 := by
  intro P
  have cover := short_axis_pairs (s:=s) xp height choices sigma_cap near
  have edge : lowerEdge gap sigma (height2 n) delta ≤ bandLow gap (height2 n) delta j := by
    have l2 : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
    have diff : (gap/2-sigma)*height2 n ≤ gap*height2 n/2-(shortCap gap (height2 n)-j) := by
      calc
        _ = gap*height2 n/2-sigma*height2 n := by ring
        _ ≤ _ := sub_le_sub_left near _
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right diff l2) _
  have primeEdge (p : ℕ) (hp : p ∈ P) := HeadTailPairDensity.mem_primeBand.mp hp
  refine HeadTailPairDensity.card_fold_of_pair (by positivity) ep
    (occupied.trans (short_axis_box j xp height choices))
    (fun m hm => cover m (occupied hm)) (fun p hp => (primeEdge p hp).1) ?_
  exact HeadTailPairDensity.no_hit_of_small_fold ep
    (fun p hp => (exp_le_exp.mpr edge).trans (primeEdge p hp).2.1) fold

private theorem charge_nonnegative (q : ℕ) : 0 ≤ eulerCharge q := by
  change 0 ≤ delta*(charge q:ℝ)
  unfold charge
  positivity

/-- Physical scales of decoded low-mark words. Equal keys need not
preserve prime magnitudes, so the cap is proved from the decoded route
and the actual prime factors. -/
theorem encoded_log_bounds {n s : ℕ} {terminal : ℕ → ℤ} {a : MarkedAxes}
    (xp : 0 < reference n) (height : 1000 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (inside : a∈source n s terminal) :
    log ((encode a).1:ℝ) ≤ (3*gap/2)*logReference n ∧
    log ((encode a).2:ℝ) ≤ longFraction*logReference n ∧
    log (((encode a).1:ℝ)*((encode a).2:ℝ)) ≤ gross*logReference n := by
  let L := logReference n
  let t := log (a.1:ℝ)
  let xs := joined a 1
  let v : Pieces xs := decodedPieces a 1
  let B := delta*(markCap (reference n) a.1:ℝ)
  let total := t+scoreSum eulerCharge xs
  let D := gross*L-total
  let longCap := longFraction*L
  let shortLimit := 3*(gap*L)/2
  have loc := source_local xp height choices inside
  obtain ⟨mp,b0,bfit,env⟩ := local_envelope height choices loc
  change 0 ≤ B at b0
  change t+B ≤ gross*L at bfit
  change Envelope eulerCharge B xs at env
  have low : t ≤ longCap := le_of_not_gt (mem_filter.mp inside).2
  have total_le : total ≤ gross*L :=
    (add_le_add le_rfl (scoreSum_le_budget b0 (fun q _ => charge_nonnegative q) env)).trans bfit
  have d0 : 0 ≤ D := sub_nonneg.mpr total_le
  have qOrd (q : ℕ) (hq : q∈xs) := joined_ordinary loc.ordinary q hq
  have q3 (q : ℕ) (hq : q∈xs) := (mem_ordinarySet.mp (qOrd q hq)).2.1
  have hp (q : ℕ) (hq : q∈xs) : 1 ≤ q := by have large := q3 q hq; omega
  have memPre (q : ℕ) (hq : q∈v.pre) : q∈xs :=
    v.join.symm ▸ (by simp [hq] : q∈v.pre++v.mid++v.suf)
  have memMid (q : ℕ) (hq : q∈v.mid) : q∈xs :=
    v.join.symm ▸ (by simp [hq] : q∈v.pre++v.mid++v.suf)
  have memSuf (q : ℕ) (hq : q∈v.suf) : q∈xs :=
    v.join.symm ▸ (by simp [hq] : q∈v.pre++v.mid++v.suf)
  have score_id : total=t+scoreSum eulerCharge v.pre+scoreSum eulerCharge v.mid+
      scoreSum eulerCharge v.suf := by
    have sums := congrArg (scoreSum eulerCharge) v.join
    simp only [scoreSum_append] at sums
    unfold total
    linarith only [sums]
  have long_short : t+scoreSum eulerCharge v.mid ≤ longCap ∧ v.rowScore eulerCharge ≤ shortLimit := by
    have route : HeadTailPhysical.Route t longCap v := loc.route
    cases route with
    | long_only fits p mid s =>
      rw [mid]
      refine ⟨fits,?_⟩
      simp only [Pieces.rowScore,p,s,scoreSum_nil,zero_add]
      norm_num [shortLimit,gap,gross,longFraction]
      linarith only [height]
    | split exceeds chosen =>
      cases chosen with
      | empty no _ _ =>
        simp only [no,scoreSum_nil,add_zero] at exceeds
        exact (lt_irrefl _ (exceeds.trans_le low)).elim
      | head q hq hs fits =>
        simp only [hq,hs,scoreSum_cons,scoreSum_nil,add_zero] at score_id
        have qin := memPre q (by simp [hq])
        have qpos : (0:ℝ) < q := Nat.cast_pos.mpr (ordinarySet_primes _ _ (qOrd q qin)).pos
        have primeCap := log_le_log qpos (mem_ordinarySet.mp (qOrd q qin)).2.2.le
        rw [log_exp] at primeCap
        have round := (ScoreSievePhysicalFootprint.charge_rounding (q3 q qin)).2
        have short : eulerCharge q ≤ shortLimit := by
          have heightL : 1000 ≤ L := height
          have primeCapL : log (q:ℝ) ≤ (31/250:ℝ)*L := primeCap
          norm_num [shortLimit,gap,gross,longFraction,delta] at round ⊢
          linarith only [primeCapL,round,heightL]
        refine ⟨by change total-longCap ≤ eulerCharge q at fits; linarith only [fits,score_id],?_⟩
        simpa only [Pieces.rowScore,hq,hs,scoreSum_cons,scoreSum_nil,add_zero] using short
      | tail q p rest hq hs before reaches =>
        have rowSorted := row_order a
        change (v.pre++v.suf).Pairwise (· > ·) at rowSorted
        simp only [hq,hs,List.singleton_append] at rowSorted
        have lt : p < q := (List.pairwise_cons.mp rowSorted).1 p List.mem_cons_self
        have le : eulerCharge p ≤ eulerCharge q := by
          change delta*(charge p:ℝ) ≤ delta*(charge q:ℝ)
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast EulerScoreLaw.charge_mono lt.le)
            (by norm_num [delta])
        have join : xs = (v.pre++v.mid)++p::rest := v.join.trans (by rw [hs])
        have env' := join ▸ env
        have pivot := HeadTailSelector.pivot_le_deficit_add_tail bfit env'
        rw [←join] at pivot
        change eulerCharge p < D+scoreSum eulerCharge rest at pivot
        change eulerCharge q+scoreSum eulerCharge rest < total-longCap at before
        change total-longCap ≤ eulerCharge q+scoreSum eulerCharge rest+eulerCharge p at reaches
        simp only [hq,hs,scoreSum_cons,scoreSum_nil,add_zero] at score_id
        refine ⟨by linarith only [reaches,score_id],?_⟩
        simp only [Pieces.rowScore,hq,hs,scoreSum_cons,scoreSum_nil,add_zero]
        have precedingCharge : eulerCharge q+scoreSum eulerCharge rest < gap*L-D := by
          unfold gap D
          unfold longCap at before
          nlinarith only [before]
        have half : eulerCharge p < gap*L/2 := by
          apply (lt_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
          rw [mul_two]
          calc
            _ < eulerCharge q+(D+scoreSum eulerCharge rest) := add_lt_add_of_le_of_lt le pivot
            _ = (eulerCharge q+scoreSum eulerCharge rest)+D := by ring
            _ < (gap*L-D)+D := add_lt_add_of_lt_of_le precedingCharge le_rfl
            _ = _ := by ring
        calc
          _ = (eulerCharge q+scoreSum eulerCharge rest)+eulerCharge p := by ring
          _ ≤ (gap*L-D)+gap*L/2 := add_le_add precedingCharge.le half.le
          _ ≤ gap*L+gap*L/2 := add_le_add (sub_le_self _ d0) le_rfl
          _ = shortLimit := by unfold shortLimit; ring
  have preBound := (log_prod_bounds (fun q hq => q3 q (memPre q hq))).1
  have sufBound := (log_prod_bounds (fun q hq => q3 q (memSuf q hq))).1
  have midBound := (log_prod_bounds (fun q hq => q3 q (memMid q hq))).1
  have wordBound := (log_prod_bounds q3).1
  have prePos : 0 < (v.pre.prod:ℝ) := Nat.cast_pos.mpr
    (LegendreP2.NestedGeometry.prod_pos (fun q hq => hp q (memPre q hq)))
  have midPos : 0 < (v.mid.prod:ℝ) := Nat.cast_pos.mpr
    (LegendreP2.NestedGeometry.prod_pos (fun q hq => hp q (memMid q hq)))
  have sufPos : 0 < (v.suf.prod:ℝ) := Nat.cast_pos.mpr
    (LegendreP2.NestedGeometry.prod_pos (fun q hq => hp q (memSuf q hq)))
  have wordPos : 0 < (xs.prod:ℝ) := Nat.cast_pos.mpr (LegendreP2.NestedGeometry.prod_pos hp)
  have markPos : (0:ℝ) < a.1 := Nat.cast_pos.mpr mp
  have readRow : (encode a).1=rowFactor v := (row_read a).symm
  have readCol : (encode a).2=columnFactor v a.1 := (col_read a).symm
  rw [readRow,readCol]
  refine ⟨?_,?_,?_⟩
  · rw [rowFactor,Nat.cast_mul,log_mul prePos.ne' sufPos.ne']
    have bound := long_short.2
    unfold Pieces.rowScore shortLimit at bound
    linarith only [preBound,sufBound,bound]
  · rw [columnFactor,Nat.cast_mul,log_mul markPos.ne' midPos.ne']
    linarith only [midBound,long_short.1]
  · rw [ScoreSievePhysicalFootprint.product_of_parts,log_mul markPos.ne' wordPos.ne']
    change t+log (xs.prod:ℝ) ≤ gross*L
    linarith only [wordBound,total_le]

private theorem log_index_le {m : ℕ} (m0 : 0 < m) :
    (m.log2:ℝ)*log 2 ≤ log (m:ℝ) := by
  rw [←log_dyad_nat]
  have lo := ((Nat.log2_eq_iff m0.ne').mp (rfl : m.log2=m.log2)).1
  exact log_le_log (Nat.cast_pos.mpr (by positivity : 0 < (2:ℕ)^m.log2)) (by exact_mod_cast lo)

/-- All occupied boxes share the long, short and area constraints used
by the geometric moments. -/
theorem box_bounds {n s : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (xp : 0 < reference n) (height : 1000 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (hit : k∈boxes n s terminal) :
    (k.1:ℝ) ≤ longFraction*height2 n ∧
      (k.2:ℝ) ≤ shortCap gap (height2 n) ∧
      (k.1:ℝ)+(k.2:ℝ) ≤ gross*height2 n := by
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hit
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
  have ⟨m0,c0⟩ := encoded_pos xp height choices ha
  have ⟨sm,lc,area⟩ := encoded_log_bounds xp height choices ha
  have lo := log_index_le m0
  have lc' := log_index_le c0
  have ll : 0 < log (2:ℝ) := log_pos (by norm_num)
  have mPos : (0:ℝ) < (encode a).1 := Nat.cast_pos.mpr m0
  have cPos : (0:ℝ) < (encode a).2 := Nat.cast_pos.mpr c0
  have sa := log_mul mPos.ne' cPos.ne'
  rw [sa] at area
  refine ⟨?_,?_,?_⟩ <;> apply le_of_mul_le_mul_of_pos_right _ ll
  · rw [mul_assoc,height2_log]
    exact lc'.trans lc
  · unfold shortCap
    rw [mul_assoc,height2_log]
    exact lo.trans sm
  · rw [add_mul,mul_assoc,height2_log]
    linarith only [lo,lc',area]

theorem gap_eq : gap=(0.1041:ℝ) := by norm_num [gap,gross,longFraction]

theorem lower_for_moments {n : ℕ} {sigma : ℝ} (height : 1000 ≤ logReference n)
    (sigma_le : sigma ≤ 0.016) : 4 ≤ lowerEdge gap sigma (height2 n) delta := by
  unfold lowerEdge
  rw [mul_assoc,height2_log,gap_eq]
  norm_num [delta]
  nlinarith only [height,
    mul_nonneg (sub_nonneg.mpr sigma_le) (show 0 ≤ logReference n by linarith only [height])]

/-- The actual original low-mark P and U sums may use any subset of
the occupied boxes. Their local short densities are bounded by the
original full projection, which uses only physical rows. -/
theorem actual_rectangle_moment (theta : Theta4) {n s : ℕ} {terminal : ℕ → ℤ}
    (xp : 0 < reference n) (height : 1000 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (T : Finset Cell) (included : T⊆boxes n s terminal)
    {rho : Cell → ℝ} {a t sigma : ℝ}
    (apos : 0 < a) (tpos : 0 < t) (sig : sigma ≤ 0.016)
    (dom : ∀ k∈T,rho k ≤ ((shortAxis n s terminal k.2).card:ℝ)/dyad k.2) :
    (∑ k∈T,rho k*dyad (a*k.1+(a+t)*k.2)) ≤
      dyad (a*(gross*height2 n)+t*shortCap gap (height2 n))*
        G a*windowMoment t gap sigma (height2 n) delta := by
  have sigcap : sigma < 3*gap/2-31/250 := by rw [gap_eq]; linarith only [sig]
  apply HeadTailWindowMoment.sum_rectangle_density theta T (shortAxis n s terminal)
    apos tpos (by norm_num [delta]) (lower_for_moments height sig)
    (fun k hk => (box_bounds xp height choices (included hk)).2.2)
  · intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    exact (box_bounds xp height choices (included hk)).2.1
  · exact fun j _ => short_axis_box j xp height choices
  · exact dom
  · exact fun j _ near => short_axis_pairs xp height choices sigcap near

theorem source_antitone (n : ℕ) (terminal : ℕ → ℤ) :
    Antitone (fun s => source n s terminal) := by
  intro s t st a h
  obtain ⟨h,low⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨?_,low⟩
  obtain ⟨mark,moduli,axes⟩ := mem_supportAt.mp h
  refine mem_supportAt.mpr ⟨mark,?_,axes⟩
  apply accepted_moduli_mono _ moduli
  unfold capAt
  split <;> exact Nat.sub_le_sub_left st _

theorem pairs_antitone (n : ℕ) (terminal : ℕ → ℤ) :
    Antitone (fun s => pairs n s terminal) :=
  fun _ _ le => image_subset_image (source_antitone n terminal le)

theorem boxes_antitone (n : ℕ) (terminal : ℕ → ℤ) :
    Antitone (fun s => boxes n s terminal) :=
  fun _ _ le => image_subset_image (pairs_antitone n terminal le)

theorem short_axis_antitone (n : ℕ) (terminal : ℕ → ℤ) (j : ℕ) :
    Antitone (fun s => shortAxis n s terminal j) := by
  intro s t st m hm
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
  obtain ⟨inside,index⟩ := mem_filter.mp hp
  exact mem_image_of_mem _ (mem_filter.mpr ⟨pairs_antitone n terminal st inside,index⟩)

theorem in_short_axis_of_pair {n s m c : ℕ} {terminal : ℕ → ℤ}
    (hit : (m,c)∈pairs n s terminal) :
    m∈shortAxis n s terminal m.log2 := by
  unfold shortAxis
  exact mem_image.mpr ⟨(m,c),mem_filter.mpr ⟨hit,rfl⟩,rfl⟩

end

end OppermannP2.HeadTailLowFootprint

#print axioms OppermannP2.HeadTailLowFootprint.pair_above_cutoff
#print axioms OppermannP2.HeadTailLowFootprint.short_axis_pairs
#print axioms OppermannP2.HeadTailLowFootprint.folded_short_axis_pairs

#print axioms OppermannP2.HeadTailLowFootprint.box_bounds

#print axioms OppermannP2.HeadTailLowFootprint.actual_rectangle_moment

#print axioms OppermannP2.HeadTailLowFootprint.short_axis_antitone
