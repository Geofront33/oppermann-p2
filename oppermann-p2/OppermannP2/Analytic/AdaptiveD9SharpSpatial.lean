import OppermannP2.Analytic.AdaptiveD9SharpColumns

/-! Use the kernel-checked volume product at the precision available for
large height, retaining the existing rectangle and support checks. -/

namespace OppermannP2.AdaptiveD9SharpSpatial

open Finset Real LegendreP2
open LegendreP2.BlockSieve (V V_pos)
open LegendreP2.DyadicPrimeMass (Theta4 boundary)
open ExplicitPrimeEstimates (ThetaRoot)
open HalfTable (halfTableVolume)
open BrunBudget (value fractionWord fractionWord_sound productWord productWord_sound)
open AdaptiveWords (profileValue)
open private A baseBound volumeSlack lower_log tail_volume
  from OppermannP2.Analytic.ExplicitPrimeEstimates

noncomputable section

set_option Elab.async false
set_option maxRecDepth 8192
set_option exponentiation.threshold 10000

theorem density_set_sharp (h : Theta4) {z : ℝ} (hz : (2:ℝ)^22 ≤ z) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ z) : (0.56088:ℝ) < V P * log z := by
  let B := Volume.sievePrimes A
  let R := P \ B
  have a : A ≤ z := by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hz
  have la := lt_of_lt_of_le (by norm_num : (0:ℝ) < 15.2482) lower_log
  have lz := la.trans_le (log_le_log (by norm_num : (0:ℝ) < A) a)
  have pr (p : ℕ) (hr : p ∈ R) : p.Prime ∧ 2^22 < p ∧ (p:ℝ) ≤ z := by
    obtain ⟨pi, pb⟩ := mem_sdiff.mp hr
    have pp := (hp p pi).1
    have big : ¬ p < 2^22 := fun hlt => pb
      (Volume.mem_sievePrimes.mpr ⟨pp, by exact_mod_cast hlt⟩)
    have hne : p ≠ 2^22 := by
      intro eq
      rw [eq] at pp
      exact (by norm_num : ¬ Nat.Prime (2^22)) pp
    exact ⟨pp, lt_of_le_of_ne (le_of_not_gt big) hne.symm, (hp p pi).2⟩
  have lower := tail_volume h a R pr
  have vR := V_pos (B:=R) fun p hr => (pr p hr).1
  have vb : baseBound ≤ V B := by
    unfold baseBound
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2^60)).mpr
    rw [mul_comm]
    change _ ≤ _ * Volume.sieveVolume A
    rw [show A = (2:ℝ)^22 by norm_num]
    exact Volume.base_product
  have memB : B ∪ R = B ∪ P := union_sdiff_self_eq_union
  have join : V (B ∪ R) = V B * V R := prod_union disjoint_sdiff
  have drop : V (B ∪ R) ≤ V P := by
    rw [memB]
    apply prod_le_prod_of_subset_of_le_one₀ subset_union_right
    · intro p hp'
      have pr : p.Prime := (mem_union.mp hp').elim
        (fun hB => (Volume.mem_sievePrimes.mp hB).1) (fun hP => (hp p hP).1)
      exact (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast pr.one_lt : (1:ℝ) < p))).le
    · intro p _ _
      exact sub_le_self _ (by positivity)
  rw [join] at drop
  have domain : baseBound * (log A * exp (-volumeSlack)) ≤ V P * log z := calc
    _ ≤ baseBound * (V R * log z) := mul_le_mul_of_nonneg_left lower (by norm_num)
    _ ≤ V B * (V R * log z) := mul_le_mul_of_nonneg_right vb (mul_nonneg vR.le lz.le)
    _ = (V B * V R) * log z := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right drop lz.le
  have ex : 0.999079 ≤ exp (-volumeSlack) := by
    convert Real.add_one_le_exp (-volumeSlack) using 1
    norm_num
  have cq := mul_le_mul_of_nonneg_left (mul_le_mul lower_log ex (by norm_num) la.le)
    (by norm_num : 0 ≤ baseBound)
  exact (by norm_num [baseBound] : (0.56088:ℝ) < baseBound * (15.2482 * 0.999079)).trans_le (cq.trans domain)

/-- At the first D9 heights, the ratio of square-root height to the
half-tent radius may be bounded much closer to two. -/
theorem normalization (theta : Theta4) {n Z : ℕ} (hn : 40001 ≤ n) (hZ : 88 ≤ Z) :
    sqrt ((n:ℝ)^2+2*n) ≤ (309:ℝ)/500*Z*halfTableVolume n Z := by
  let z := boundary Z
  have hz : (2:ℝ)^22 ≤ z := by
    dsimp [z,boundary]
    rw [←Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h : (88:ℝ) ≤ Z := by exact_mod_cast hZ
    push_cast
    linarith
  let VZ := V (HalfTable.quarterPrefix Z)
  have vp : 0 ≤ VZ := (V_pos (fun _ hp => (HalfTable.mem_quarterPrefix.mp hp).1)).le
  have volume := density_set_sharp theta hz (HalfTable.quarterPrefix Z)
    (fun _ hp => ⟨(HalfTable.mem_quarterPrefix.mp hp).1,(HalfTable.mem_quarterPrefix.mp hp).2.le⟩)
  change _ < VZ * log z at volume
  have logBound : log z ≤ (Z:ℝ)/4*0.6931471808 := by
    dsimp [z]
    rw [LegendreP2.DyadicPrimeMass.boundary_log]
    gcongr
    exact Real.log_two_lt_d9.le
  have density := volume.trans_le (mul_le_mul_of_nonneg_left logBound vp)
  have K : (20001:ℝ)/10000 ≤ (309:ℝ)/500*Z*VZ := by linarith only [density]
  have nn : n+1 ≤ 2*halfRadius n+2 := by unfold halfRadius; omega
  have rr : 20000 ≤ halfRadius n := by unfold halfRadius; omega
  have nn' : (n:ℝ)+1 ≤ 2*(halfRadius n:ℝ)+2 := by exact_mod_cast nn
  have rr' : (20000:ℝ) ≤ halfRadius n := by exact_mod_cast rr
  have root : sqrt ((n:ℝ)^2+2*n) ≤ (n:ℝ)+1 := by
    rw [←Real.sqrt_sq (by positivity : 0 ≤ (n:ℝ)+1)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  calc
    _ ≤ (20001:ℝ)/10000*halfRadius n := by linarith only [root,nn',rr']
    _ ≤ ((309:ℝ)/500*Z*VZ)*halfRadius n := mul_le_mul_of_nonneg_right K (Nat.cast_nonneg _)
    _ = _ := by unfold VZ halfTableVolume; ring

def normWord : ℕ := fractionWord (309*190) 500

def spatialWord (capWord q : ℕ) (cost : ℕ → ℕ) : ℕ :=
  productWord capWord (∑ r ∈ range q, productWord normWord (cost r))

theorem spatial_of_cells (theta : Theta4) {n A q capWord : ℕ} (hn : 40001 ≤ n)
    (P D : Finset ℕ) (w c : ℕ → ℝ) {cap : ℝ} (capPos : 0 < cap) (capBound : cap ≤ value capWord)
    (covered : ∀ d ∈ D, d.log2 < q) (cell : ℕ → ℕ)
    (bounds : ∀ r < q,
      |halfTentRectangle n A (D.filter fun d => d.log2=r) P c (fun p => w p/cap)| /
        sqrt ((n:ℝ)^2+2*n) ≤ value (cell r)) :
    |halfTentRectangle n A P D w c| ≤ profileValue (spatialWord capWord q cell) * halfTableVolume n 190 := by
  let S := sqrt ((n:ℝ)^2+2*n)
  let W := halfTableVolume n 190
  let R (r : ℕ) := halfTentRectangle n A (D.filter fun d => d.log2=r) P c (fun p => w p/cap)
  have hnPos : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have sp : 0 < S := by dsimp [S]; positivity
  have vol : 0 ≤ W := by
    unfold W halfTableVolume
    exact mul_nonneg (Nat.cast_nonneg _) (V_pos (fun _ hp => (HalfTable.mem_quarterPrefix.mp hp).1)).le
  have rn : (309:ℝ)/500*190 ≤ value normWord := by
    unfold normWord
    rw [show (309:ℝ)/500*190 = ((309*190:ℕ):ℝ)/500 by norm_num]
    exact fractionWord_sound (309*190) 500 (by decide)
  have normalize : S ≤ value normWord * W :=
    (normalization theta hn (Z:=190) (by decide)).trans (mul_le_mul_of_nonneg_right rn vol)
  have norm_cells (r : ℕ) (hr : r ∈ range q) :
      |R r| ≤ value (productWord normWord (cell r))*W := by
    have bound := (div_le_iff₀ sp).mp (bounds r (mem_range.mp hr))
    have pos : 0 ≤ value (cell r) := by unfold value; positivity
    calc
      _ ≤ value (cell r)*S := bound
      _ ≤ value (cell r)*(value normWord*W) := mul_le_mul_of_nonneg_left normalize pos
      _ = (value normWord*value (cell r))*W := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (productWord_sound _ _) vol
  have sum_bound : |∑ r ∈ range q, R r| ≤
      value (∑ r ∈ range q, productWord normWord (cell r))*W := by
    apply (abs_sum_le_sum_abs ..).trans
    simpa only [←sum_mul,value,Nat.cast_sum,sum_div] using sum_le_sum norm_cells
  have partition : (∑ r ∈ range q, R r) =
      halfTentRectangle n A D P c (fun p => w p/cap) :=
    BrunLedger.modulus_partition n A D P (range q) c (fun p => w p/cap)
      (fun d hd => mem_range.mpr (covered d hd))
  have convert : halfTentRectangle n A P D w c =
      cap*halfTentRectangle n A D P c (fun p => w p/cap) := by
    unfold halfTentRectangle
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro d _
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    rw [mul_comm p d]
    field_simp [capPos.ne']
  have values : profileValue (spatialWord capWord q cell) = value (spatialWord capWord q cell) := by
    simp only [profileValue,value,BrunBudget.unit,Nat.cast_pow,Nat.cast_ofNat]
  rw [values, convert, ←partition, abs_mul, abs_of_pos capPos]
  apply (mul_le_mul_of_nonneg_left sum_bound capPos.le).trans
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ vol
  apply le_trans _ (productWord_sound capWord _)
  exact mul_le_mul_of_nonneg_right capBound (by unfold value; positivity)


open AdaptiveD9RepricedCells (capWord markerCap markerWeight)
open AdaptiveD9RepricedHarmonic (marks weight)
open AdaptiveSecondRectangle (modulusBin)
open private markerCap_pos_at markerCap_le_at from OppermannP2.Analytic.AdaptiveD9RepricedCells
open private modulus_facts from OppermannP2.Analytic.AdaptiveSecondRectangle
open HalfTable (quarterPrefix)

theorem spatial_at (theta : Theta4) {n A Y i j q : ℕ} (hn : 40001 ≤ n)
    (hy : 872 ≤ Y) (hi : i ∈ Ico 47 218) (level : j ≤ 4*q) (hq : 2 ≤ q)
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : AdaptiveSupport.Brackets (quarterPrefix 190) rows) (cost : ℕ → ℕ)
    (bounds : ∀ r < q,
      |halfTentRectangle n A (modulusBin rows j r) (marks Y i) AdaptiveWindow.sign (markerWeight Y i)| /
        sqrt ((n:ℝ)^2+2*n) ≤ value (cost r)) :
    |halfTentRectangle n A (marks Y i) (AdaptiveWindow.moduli (rows true j)) (weight Y) AdaptiveWindow.sign|
      ≤ AdaptiveWords.profileValue (spatialWord (capWord Y i) q cost) * halfTableVolume n 190 := by
  apply spatial_of_cells theta hn _ _ _ _ (markerCap_pos_at hy hi) (markerCap_le_at hy i)
  · intro d hd
    have h := modulus_facts brackets level hq hd
    exact (Nat.log2_lt h.1.ne_zero).mpr h.2
  · exact bounds

theorem spatial (theta : Theta4) {n A Y i j q : ℕ} (hn : 40001 ≤ n)
    (hy : 955 ≤ Y) (hi : i ∈ Ico 47 218) (level : j ≤ 4*q) (hq : 2 ≤ q)
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : AdaptiveSupport.Brackets (quarterPrefix 190) rows) (cost : ℕ → ℕ)
    (bounds : ∀ r < q,
      |halfTentRectangle n A (modulusBin rows j r) (marks Y i) AdaptiveWindow.sign (markerWeight Y i)| /
        sqrt ((n:ℝ)^2+2*n) ≤ value (cost r)) :
    |halfTentRectangle n A (marks Y i) (AdaptiveWindow.moduli (rows true j)) (weight Y) AdaptiveWindow.sign|
      ≤ AdaptiveWords.profileValue (spatialWord (capWord Y i) q cost) * halfTableVolume n 190 :=
  spatial_at theta hn (by omega) hi level hq brackets cost bounds

open AdaptiveD9SharpMass (StrongTheta)
open AdaptiveD9SharpColumns (harmonic)
open AdaptiveD9RepricedHarmonic (MarkerBound)
open AdaptiveD9RepricedColumns (Checked column cell proposedDensity)
open private cofactor_word root_bill from OppermannP2.Analytic.AdaptiveD9LocalColumns
open private sharp_bill from OppermannP2.Analytic.AdaptiveD9SharpColumns
open private enough_height from OppermannP2.Analytic.AdaptiveFirstLedger
open private enough48 from OppermannP2.Analytic.WeightedFirstMarkedChecks
open private WeightedFirstMarked.bracket WeightedFirstMarked.bin_unit from OppermannP2.Analytic.WeightedFirstMarked

def computedRefined (Y : ℕ) (data : Array WeightedFirstMarkedData.Column) (i : ℕ) : ℕ :=
  spatialWord (capWord Y i) (column data i).modulusEnd (fun r => (cell data i r).proposed)

theorem marker_at (theta : Theta4) (root : ThetaRoot) (strong : StrongTheta) {n A a Y i : ℕ}
    {data : Array WeightedFirstMarkedData.Column}
    (height : 2^a ≤ (n^2+2*n)^4) (nh : 40001 ≤ n) (hy : 872 ≤ Y)
    (hA : A=n^2 ∨ A=n*(n+1)) (hi : i ∈ Ico 47 218) (checked : Checked a Y data i)
    (earlyRange : ∀ r < (column data i).modulusEnd, (cell data i r).method = .early →
       43+2*(r+i)+2 ≤ a/4) :
    MarkerBound Y n A i (AdaptiveD9SharpColumns.harmonic Y data i + computedRefined Y data i) := by
  obtain ⟨fit, level, q, _, cells⟩ := checked
  have j : (column data i).level ≤ 4*(column data i).modulusEnd := by omega
  have hn : 1999 ≤ n := by omega
  have bracket := WeightedFirstMarked.bracket root
  have bounds := spatial_at theta nh hy hi j q bracket
    (fun r => (cell data i r).proposed) (fun r hr => by
      obtain ⟨same, valid, bill⟩ := cells ⟨r,hr⟩
      dsimp only at same valid bill
      rw [← bill]
      apply AdaptiveD9RepricedCells.sound_at theta hn hA height hy hi bracket _ _ valid (earlyRange r hr)
      rw [same]
      dsimp only [proposedDensity]
      by_cases early : r < (column data i).early
      · rw [ite_eq_left early]
        exact WeightedFirstMarked.bin_unit root _ _
      · rw [ite_eq_right early]
        exact AdaptiveD9RepricedCells.density root fit q j hr)
  change |_| ≤ profileValue (computedRefined Y data i)*halfTableVolume n 190 at bounds
  obtain ⟨lower, upper⟩ := mem_Ico.mp hi
  have ordered : FineD9.markedBitLo 190 i < FineD9.markedBitHi Y i := by
    unfold FineD9.markedBitLo FineD9.markedBitHi
    omega
  have span : FineD9.markedBitHi Y i ≤ FineD9.markedBitLo 190 i+16 := by
    unfold FineD9.markedBitLo FineD9.markedBitHi
    omega
  have logLower : 26 ≤ 69*FineD9.markedBitLo 190 i/1600 := by unfold FineD9.markedBitLo; omega
  have cutoff : FineD9.markedBitHi Y i ≤ 4*Y := min_le_left _ _
  have relative := AdaptivePackedWideError.harmonic_of_lane root true fit
  rw [show AdaptiveBracket.direction true = 1 by rfl, one_mul] at relative
  by_cases high : 63 ≤ i
  · unfold AdaptiveD9SharpColumns.harmonic
    rw [ite_eq_left high]
    have lo : 1008 ≤ FineD9.markedBitLo 190 i := by unfold FineD9.markedBitLo; omega
    exact cofactor_word n A (by omega) (by omega) ordered cutoff
      (sharp_bill strong lo ordered span logLower cutoff) bracket relative bounds
  · unfold AdaptiveD9SharpColumns.harmonic AdaptiveD9LocalColumns.harmonic
    rw [ite_eq_right high, ite_eq_left (show i ≤ 62 by omega)]
    have lo : 752 ≤ FineD9.markedBitLo 190 i := by unfold FineD9.markedBitLo; omega
    have top : FineD9.markedBitHi Y i ≤ 1008 := by unfold FineD9.markedBitHi; omega
    exact cofactor_word n A (by omega) (by omega) ordered cutoff
      (root_bill root lo top ordered span logLower cutoff) bracket relative bounds

theorem marker (theta : Theta4) (root : ThetaRoot) (strong : StrongTheta) {n A a Y i : ℕ}
    {data : Array WeightedFirstMarkedData.Column}
    (height : 2^a ≤ (n^2+2*n)^4) (amin : 1956 ≤ a) (hy : 955 ≤ Y)
    (hA : A=n^2 ∨ A=n*(n+1)) (hi : i ∈ Ico 47 218) (checked : Checked a Y data i) :
    MarkerBound Y n A i (AdaptiveD9SharpColumns.harmonic Y data i + computedRefined Y data i) := by
  have first : 2^1956 ≤ (n^2+2*n)^4 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) amin).trans height
  have large := (by decide : 40001 ≤ (2:ℕ)^48).trans (enough48 first)
  apply marker_at theta root strong height large (by omega) hA hi checked
  intro r hr early
  have valid := (checked.2.2.2.2 ⟨r,hr⟩).2.1
  change AdaptiveD9RepricedCells.Valid a i r (cell data i r).method at valid
  rw [early] at valid
  change 43+2*(r+i)+2 ≤ 489 at valid
  omega

#print axioms marker_at

end
end OppermannP2.AdaptiveD9SharpSpatial
