import D9SplitChart

/-! On the complement of the Fourier chart, the long axis is either tiny
or the short coordinate is at most fifteen. Direct odd-tent discrepancy
bounds suffice on the common zero-shift support at height 1000. -/

namespace OppermannP2.D9Ray1000Other

open Finset Real LegendreP2.Comparison
open LegendreP2.FullScore (Cell)
open D9Ray1230Assembly (admissibleTerminal sumMean)
open D9Ray1077Assembly (markBoundary radiusVolume)
open MarkedBoundarySplit (lowBox)
open TentTailCount (reference logReference cutoff)
open TailHeight (height2 height2_log)
open PrefixCrossedMomentsAudit (dyad)
open ScoreSieveShiftedMass (shiftWidth)
open ScoreSievePhysicalAxes ScoreSieveShiftedAssembly
open OccupiedSupport (pairsAt boxesAt pairs_at_shift_mono)
open ShiftedActualProjection (pointsAt index coefficientAt)
open private dyad_pos dyad_order dyad_add pow_dyad from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private card_mul_cap right_of_log2 units dyad_at_height from ShiftedExceptional
open private coefficient_unit from ShiftedExceptional1230
open private abs_mean_le from ShiftedFoldPaid
open scoped Classical

noncomputable section

local notation "b₀" => (0.4425:ℝ)

def otherBoxesAt (n : ℕ) (b : ℝ) (terminal : ℕ → ℤ) : Finset Cell :=
  boxesAt n 0 b terminal \ D9SplitChart.mainBoxes n b terminal

def otherBoxes (n : ℕ) (terminal : ℕ → ℤ) : Finset Cell :=
  otherBoxesAt n b₀ terminal

private theorem point_cap {n A B s : ℕ} {terminal : ℕ → ℤ} {geometry : ℝ} {k x : Cell}
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (wide : 2 ≤ B-A) (cut : 3 ≤ cutoff n)
    (height : 4 ≤ logReference n) (geometryFit : geometry ≤ 0.467) (choices : admissibleTerminal n terminal)
    (hx : x∈pointsAt n s geometry terminal k) :
    |coefficientAt n s geometry terminal x*ScoreSieveOddTent.discrepancy (B-A) A (x.1*x.2)| ≤
      (x.1:ℝ)*x.2/(2*(halfRadius (B-A):ℝ)) := by
  have xp : 0 < reference n := by positivity
  have center : reference n/2 ≤ A := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    have twoN : 2*n ≤ n^2 := by simpa only [pow_two,Nat.mul_comm] using Nat.mul_le_mul_right n hn
    exact_mod_cast (show n^2+2*n ≤ A*2 by omega)
  have logTwo : log (2:ℝ) ≤ 1 := log_two_lt_d9.le.trans (by norm_num)
  have physical := (mem_filter.mp hx).1
  obtain ⟨a,asrc,eq⟩ := mem_image.mp physical
  have member := (mem_filter.mp asrc).1
  have valid := admissible_at cut member
  have ord := encoded_odd valid (ordinarySet_odd _)
  rw [eq] at ord
  have positiveModulus := Nat.mul_pos ord.1.pos ord.2.pos
  obtain ⟨_,_,_,_,_,logs⟩ := OccupiedBoxGeometry.source_geometry_at
    (by linarith only [height]) geometryFit choices asrc
  rw [eq] at logs
  have fit : (x.1*x.2:ℕ) ≤ A := by
    have pp : 0 < (x.1:ℝ) := Nat.cast_pos.mpr ord.1.pos
    have qp : 0 < (x.2:ℝ) := Nat.cast_pos.mpr ord.2.pos
    have cap : log ((x.1:ℝ)*x.2) ≤ log (reference n/2) := by
      rw [log_mul pp.ne' qp.ne',log_div xp.ne' (by norm_num : (2:ℝ)≠0)]
      linarith only [logs,height,logTwo]
    have v := (log_le_log_iff (mul_pos pp qp) (by positivity : 0<reference n/2)).mp cap
    exact_mod_cast v.trans center
  unfold coefficientAt
  rw [ite_eq_left physical,←eq,decode_encode valid (ordinarySet_primes _),eq,abs_mul]
  have d := (ScoreSieveOddTent.abs_discrepancy_le wide (ord.1.mul ord.2) positiveModulus fit).trans (min_le_right _ _)
  exact (mul_le_mul (coefficient_unit height member) d (abs_nonneg _) zero_le_one).trans_eq (by
    push_cast
    ring)

private theorem sum_low_cap {n A B s : ℕ} {terminal : ℕ → ℤ} {geometry : ℝ} (markCut : ℝ)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (wide : 2 ≤ B-A) (cut : 3 ≤ cutoff n)
    (height : 4 ≤ logReference n) (geometryFit : geometry ≤ 0.467) (choices : admissibleTerminal n terminal) (K : Finset Cell) :
    |∑ k∈K,lowBox n A B s geometry markCut terminal k| ≤
      ∑ x∈(pairsAt n 0 geometry terminal).filter (fun x => index x∈K),
        (x.1:ℝ)*x.2/(2*(halfRadius (B-A):ℝ)) := by
  let pay (x : Cell) := (x.1:ℝ)*x.2/(2*(halfRadius (B-A):ℝ))
  have box (k : Cell) : |lowBox n A B s geometry markCut terminal k| ≤
      ∑ x∈pointsAt n 0 geometry terminal k,pay x := by
    unfold lowBox
    refine ((abs_sum_le_sum_abs ..).trans (sum_le_sum (fun _ hx =>
      point_cap hn ha wide cut height geometryFit choices (mem_filter.mp hx).1))).trans ?_
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx
      obtain ⟨physical,whereAt⟩ := mem_filter.mp (mem_filter.mp hx).1
      exact mem_filter.mpr ⟨pairs_at_shift_mono (Nat.zero_le s) physical,whereAt⟩
    · intro x _ _
      positivity
  refine ((abs_sum_le_sum_abs ..).trans (sum_le_sum (fun k _ => box k))).trans_eq ?_
  change (∑ k∈K,∑ x∈pointsAt n 0 geometry terminal k,pay x) =
    ∑ x∈(pairsAt n 0 geometry terminal).filter (fun x => index x∈K),pay x
  rw [←sum_fiberwise_of_maps_to (fun x hx => (mem_filter.mp hx).2) pay]
  apply sum_congr rfl
  intro k hk
  congr 1
  ext x
  simp only [pointsAt,mem_filter]
  exact ⟨fun s => ⟨⟨s.1,s.2 ▸ hk⟩,s.2⟩,fun s => ⟨s.1.1,s.2⟩⟩

private theorem pair_bounds {n : ℕ} {terminal : ℕ → ℤ} {x : Cell} {b : ℝ}
    (height : 4 ≤ logReference n) (lower : 0.442 ≤ b) (upper : b ≤ b₀) (choices : admissibleTerminal n terminal)
    (px : x∈pairsAt n 0 b terminal) :
    0 < x.1 ∧ 0 < x.2 ∧ (x.1:ℝ) ≤ dyad (0.162*height2 n) ∧
      (x.2:ℝ) ≤ dyad (0.4425*height2 n) := by
  obtain ⟨a,asrc,eq⟩ := mem_image.mp px
  obtain ⟨_,rowPos,colPos,short,long,_⟩ := OccupiedBoxGeometry.source_geometry_at
    (by linarith only [height]) (upper.trans (by norm_num)) choices asrc
  rw [eq] at rowPos colPos short long
  have rp : 0 < (x.1:ℝ) := Nat.cast_pos.mpr rowPos
  have cp : 0 < (x.2:ℝ) := Nat.cast_pos.mpr colPos
  refine ⟨rowPos,colPos,(log_le_log_iff rp (dyad_pos _)).mp ?_,(log_le_log_iff cp (dyad_pos _)).mp ?_⟩
  · rw [dyad_at_height]
    have h0 : 0 ≤ logReference n := by linarith only [height]
    have w : 3*(0.55-b)/2 ≤ 0.162 := by linarith only [lower]
    exact short.trans (mul_le_mul_of_nonneg_right w h0)
  · rw [dyad_at_height]
    exact long.trans (mul_le_mul_of_nonneg_right upper (by linarith only [height]))

private theorem direct_988 {h L r : ℝ} (height : 988 ≤ h)
    (scale : L = h*log 2) (lp : 0 < L) (rp : 0 < r)
    (rad : 0.4949*dyad (h/2) ≤ r) :
    229*dyad (0.885*h)/(2*r) ≤ (r/L)*(1e-28*0.56/(31/250)) := by
  have rad' : 0.4851*dyad (h/2) ≤ r :=
    (mul_le_mul_of_nonneg_right (by norm_num) (dyad_pos _).le).trans rad
  have direct := units lp rp (by norm_num : (0:ℝ) ≤ 229) rad' (rate:=0.885)
  rw [show (0.885-1:ℝ) = -0.115 by norm_num] at direct
  have decay := FeeWeightedInverse.anchored (h₀:=988) (rate:=-0.115) (by norm_num) height 1
    (by norm_num; linarith only [Real.log_two_gt_d9])
  rw [pow_one] at decay
  have start : dyad (-0.115*988) ≤ 1/(2:ℝ)^113 := by
    apply (dyad_order (by norm_num : (-0.115:ℝ)*988 ≤ -(113:ℕ))).trans_eq
    unfold dyad
    rw [rpow_neg (by norm_num : (0:ℝ)≤2),rpow_natCast,one_div]
  have endpoint : (229*(988*log 2)/(2*(0.4851:ℝ)^2))*((h/988)*dyad (-0.115*h)) ≤
      (1e-28*0.56/(31/250):ℝ) := by
    refine (mul_le_mul_of_nonneg_left (decay.trans start) (by positivity)).trans ?_
    norm_num
    linarith only [Real.log_two_lt_d9]
  have pay : (229*L/(2*(0.4851:ℝ)^2))*dyad (-0.115*h) ≤ (1e-28*0.56/(31/250):ℝ) := by
    rw [scale,show 229*(h*log 2)/(2*(0.4851:ℝ)^2) =
      (229*(988*log 2)/(2*(0.4851:ℝ)^2))*(h/988) by ring,mul_assoc]
    exact endpoint
  exact direct.trans (mul_le_mul_of_nonneg_left pay (div_nonneg rp.le lp.le))

private theorem other_cap {n A B : ℕ} {terminal : ℕ → ℤ} {b : ℝ}
    (height : 988 ≤ height2 n) (lower : 0.442 ≤ b) (upper : b ≤ b₀)
    (choices : admissibleTerminal n terminal)
    (rad : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ)) :
    (∑ x∈(pairsAt n 0 b terminal).filter (fun x => index x∈otherBoxesAt n b terminal),
      (x.1:ℝ)*x.2/(2*(halfRadius (B-A):ℝ))) ≤
      ((halfRadius (B-A):ℝ)/logReference n)*(1e-28*0.56/(31/250)) := by
  let h := height2 n
  let L := logReference n
  let r : ℝ := halfRadius (B-A)
  let P := (pairsAt n 0 b terminal).filter (fun x => index x∈otherBoxesAt n b terminal)
  let tiny (x : Cell) : Prop := ((index x).1:ℝ) ≤ 0.1*h
  let pay (x : Cell) := (x.1:ℝ)*x.2/(2*r)
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ)≤988).trans height
  have low : 4 ≤ L := by
    have q := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ)≤2))
    rw [height2_log] at q
    linarith only [q,Real.log_two_gt_d9]
  have lp : 0 < L := (by norm_num : (0:ℝ)<4).trans_le low
  have rp : 0 < r := (mul_pos (by norm_num) (dyad_pos _)).trans_le rad
  have small_support (x : Cell) (hx : x∈P.filter tiny) :
      0 < x.1 ∧ (x.1:ℝ)≤dyad (0.162*h) ∧ 0 < x.2 ∧ (x.2:ℝ) ≤ 2*dyad (0.1*h) := by
    obtain ⟨inP,tiny_x⟩ := mem_filter.mp hx
    obtain ⟨row0,col0,rowCap,_⟩ := pair_bounds low lower upper choices (mem_filter.mp inP).1
    change (x.2.log2:ℝ) ≤ 0.1*h at tiny_x
    exact ⟨row0,rowCap,col0,(right_of_log2 col0).le.trans (mul_le_mul_of_nonneg_left (dyad_order tiny_x) (by norm_num))⟩
  have thin_support (x : Cell) (hx : x∈P.filter (fun x => ¬ tiny x)) :
      0 < x.1 ∧ (x.1:ℝ)≤15 ∧ 0 < x.2 ∧ (x.2:ℝ)≤dyad (0.4425*h) := by
    obtain ⟨inP,tiny_x⟩ := mem_filter.mp hx
    obtain ⟨physical,other⟩ := mem_filter.mp inP
    have choose := mem_sdiff.mp other
    have line : 0.1*h < ((index x).1:ℝ) := lt_of_not_ge tiny_x
    have short : (index x).2 < 4 := by
      by_contra! atLeast
      exact choose.2 (mem_filter.mpr ⟨mem_filter.mpr ⟨choose.1,line,by omega⟩,atLeast⟩)
    obtain ⟨row0,col0,_,colCap⟩ := pair_bounds low lower upper choices physical
    have power : (2:ℕ)^(x.1.log2+1) ≤ 2^4 := Nat.pow_le_pow_right (by decide) short
    have rowCap := ((Nat.log2_eq_iff row0.ne').mp (rfl : x.1.log2=x.1.log2)).2.trans_le power
    have rowCap' : x.1 ≤ 15 := by norm_num at rowCap; omega
    exact ⟨row0,by exact_mod_cast rowCap',col0,colCap⟩
  have small := card_mul_cap (P.filter tiny) (dyad_pos _).le
    (mul_nonneg (by norm_num) (dyad_pos _).le) rp small_support
  have thin := card_mul_cap (P.filter (fun x => ¬tiny x)) (by norm_num : (0:ℝ)≤15)
    (dyad_pos _).le rp thin_support
  have small_eq : (dyad (0.162*h)*(2*dyad (0.1*h)))^2=4*dyad (0.524*h) := by
    rw [show dyad (0.162*h)*(2*dyad (0.1*h))=2*dyad (0.262*h) by
      rw [show 0.262*h=0.162*h+0.1*h by ring,dyad_add]; ring]
    rw [mul_pow,pow_dyad,show 0.262*h*(2:ℕ)=0.524*h by push_cast; ring]
    norm_num
  have thin_eq : (15*dyad (0.4425*h))^2=225*dyad (0.885*h) := by
    rw [mul_pow,pow_dyad]
    norm_num
    ring_nf
  rw [small_eq] at small
  rw [thin_eq] at thin
  have tiny_rate : dyad (0.524*h) ≤ dyad (0.885*h) := dyad_order (by linarith only [h0])
  change (∑ x∈P,pay x) ≤ _
  rw [←sum_filter_add_sum_filter_not P tiny pay]
  refine (add_le_add small thin).trans ?_
  calc
    _ ≤ 229*dyad (0.885*h)/(2*r) := by
      rw [←add_div]
      exact div_le_div_of_nonneg_right (by linarith only [tiny_rate]) (by positivity)
    _ ≤ _ := direct_988 height (height2_log n).symm lp rp rad

theorem other_on_ray_at {n A B : ℕ} {terminal : ℕ → ℤ} {b : ℝ}
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (wide : 2 ≤ B-A) (height : 988 ≤ height2 n) (cut : 3 ≤ cutoff n)
    (lower : 0.442 ≤ b) (upper : b ≤ b₀)
    (rad : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ))
    (volume : 0.56/((31/250:ℝ)*logReference n) ≤ Volume.sieveVolume (cutoff n))
    (choices : admissibleTerminal n terminal) :
    |sumMean n (otherBoxesAt n b terminal) (fun k s => lowBox n A B s b markBoundary terminal k)| ≤
      1e-28*radiusVolume n A B := by
  let L := logReference n
  let r : ℝ := halfRadius (B-A)
  have r0 : 0 ≤ r := by unfold r; positivity
  have low : 4 ≤ L := by
    have q := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ)≤2))
    rw [height2_log] at q
    linarith only [q,Real.log_two_gt_d9]
  apply abs_mean_le (show 0 < shiftWidth L by simp [shiftWidth])
  intro s _ t _
  calc
    _ ≤ ∑ x∈(pairsAt n 0 b terminal).filter (fun x => index x∈otherBoxesAt n b terminal),
      (x.1:ℝ)*x.2/(2*r) := sum_low_cap markBoundary hn ha wide cut low (upper.trans (by norm_num)) choices _
    _ ≤ (r/L)*(1e-28*0.56/(31/250)) := other_cap height lower upper choices rad
    _ = 1e-28*(r*(0.56/((31/250:ℝ)*L))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left volume r0) (by norm_num)

theorem other_on_ray {n A B : ℕ} {terminal : ℕ → ℤ}
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (wide : 2 ≤ B-A) (height : 1000 ≤ height2 n) (cut : 3 ≤ cutoff n)
    (rad : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ))
    (volume : 0.56/((31/250:ℝ)*logReference n) ≤ Volume.sieveVolume (cutoff n))
    (choices : admissibleTerminal n terminal) :
    |sumMean n (otherBoxes n terminal) (fun k s => lowBox n A B s b₀ markBoundary terminal k)| ≤
      1e-28*radiusVolume n A B :=
  other_on_ray_at hn ha wide (le_trans (by norm_num) height) cut (by norm_num) le_rfl rad volume choices

#print axioms other_on_ray_at
#print axioms other_on_ray

end
end OppermannP2.D9Ray1000Other
