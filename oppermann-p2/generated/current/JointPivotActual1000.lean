import JointPivotColumnBand1000
import JointPivotEndpoint1000
import JointPivotLossMoment1077
import D9SplitFold

/-! The endpoint moment prices the actual chart on its passing rows and
columns. Its remaining input is one family of fixed loss-coordinate
quotes for each stop state. -/
namespace OppermannP2.JointPivotActual1000

open Finset Real
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open TentTailCount (reference logReference cutoff)
open TailHeight (height2 height2_log)
open PrefixCrossedMomentsAudit (dyad)
open D9Ray1230Assembly (Chart admissibleTerminal nonemptyCuts)
open D9SplitChart (mainBoxes)
open D9Ray1077Assembly (radiusVolume)
open ShiftedTailTransport (tailRowsAt payoffAt)
open D9NonemptyIdentity1077 (group positiveFactor)
open D9SplitFold (nonemptyColumns)
open ShiftedTailTransport (comparisonAddressSize)
open ScoreSieveWordMasks (comparisonCost)
open HeadTailBoxKernel (tailFee)
open JointPivotColumnBand1000 (rawMass ordinaryMoment markedMoment)
open JointPivotLowRows1000 (passingCols shortLossSlot areaLossSlot rho)
open JointPivotMasks1000 (passingRows)
open JointPivotPhysical1077 (degree areaLoss)
open JointPivotPhysical1000 (boundary gap center shortLoss)
open JointPivotSmoothRatio1000 (shortLimit)
open JointPivotLossMoment1077 (crossedMoment crossed_two_loss)
open private geometric_nonneg from JointPivotLossMoment1077
open private dyad_pos from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open ActualMarkedIdentityBox (guardedEnergy)
open CompleteSincShellPayment (positiveDyad)
open private axis_scaling from ImprovedInverseMoments
open scoped Classical

noncomputable section

def comparisonFee (n : ℕ) : ℝ := tailFee 1 (comparisonCost (comparisonAddressSize n))

def lowBoxesAt (n : ℕ) (b : ℝ) (terminal : ℕ → ℤ) : Finset Cell :=
  (mainBoxes n b terminal).filter fun k => ¬(0.426*height2 n ≤ (k.1:ℝ))

abbrev lowBoxes (n : ℕ) (terminal : ℕ → ℤ) : Finset Cell :=
  lowBoxesAt n boundary terminal

private theorem long_pos {n : ℕ} {terminal : ℕ → ℤ} {k : Cell} (height : 1000 ≤ height2 n)
    (hit : k ∈ mainBoxes n boundary terminal) : 0 < k.1 := by
  have span := (mem_filter.mp (mem_filter.mp hit).1).2.1
  exact_mod_cast (show (0:ℝ) < k.1 by linarith only [span,height])

/-- The low-long price retains actual passing rows separately for each
mark and suffix parity, and supplies only their weighted positive cost. -/
structure LowPositiveAt (n A B : ℕ) (b cap : ℝ) (terminal : ℕ → ℤ) (chart : Chart n) where
  rows : ℕ → Cell → (Bool×Bool) → Finset ℕ
  cols : ℕ → Cell → (Bool×Bool) → Finset ℕ
  rho : ℕ → Cell → (Bool×Bool) → ℝ
  rows_subset : ∀ s k, k ∈ lowBoxesAt n b terminal → ∀ g, rows s k g ⊆ tailRowsAt n b terminal k
  cols_subset : ∀ s k, k ∈ lowBoxesAt n b terminal → ∀ g, cols s k g ⊆ group n (nonemptyColumns n b terminal k) g
  inactive_row : ∀ s k, k ∈ lowBoxesAt n b terminal → ∀ g,
    ∀ d ∈ tailRowsAt n b terminal k, d ∉ rows s k g → ∀ m ∈ group n (nonemptyColumns n b terminal k) g,
      payoffAt n A B s b terminal (chart k s) d m = 0
  inactive_col : ∀ s k, k ∈ lowBoxesAt n b terminal → ∀ g, ∀ m ∈ group n (nonemptyColumns n b terminal k) g,
    m ∉ cols s k g → ∀ d ∈ tailRowsAt n b terminal k,
      payoffAt n A B s b terminal (chart k s) d m = 0
  bounds : ∀ s k, k ∈ lowBoxesAt n b terminal → ∀ g, 0 ≤ rho s k g ∧ rho s k g ≤ 1
  harmonic : ∀ s k, k ∈ lowBoxesAt n b terminal → ∀ g,
    (∑ d ∈ rows s k g,1/(d:ℝ)) ≤ rho s k g
  paid : ∀ s, comparisonFee n*(halfRadius (B-A):ℝ)*
    (∑ k ∈ lowBoxesAt n b terminal, ∑ g : Bool×Bool,
      sqrt (((2^k.1:ℕ):ℝ)*guardedEnergy n b (cols s k g))*
        positiveFactor (2^k.1) (2^k.2) (reference n) (rho s k g)) ≤ cap*radiusVolume n A B

abbrev LowPositive (n A B : ℕ) (terminal : ℕ → ℤ) (chart : Chart n) :=
  LowPositiveAt n A B boundary 0.00312 terminal chart

def norm (n s : ℕ) (terminal : ℕ → ℤ) (x : Cell) (chart : Chart n) (mode : Bool) : ℝ :=
  let M : ℝ := (2^x.1:ℕ)
  (sqrt (4*M*guardedEnergy n boundary (passingCols n s terminal x chart (false,mode)))+
    sqrt (4*M*guardedEnergy n boundary (passingCols n s terminal x chart (true,mode))))/1.644

def weight (n s : ℕ) (terminal : ℕ → ℤ) (x : Cell) (chart : Chart n) (mode : Bool) : ℝ :=
  norm n s terminal x chart mode*rho n x (false,mode)

theorem norm_le_one {n s : ℕ} {terminal : ℕ → ℤ} {x : Cell} (lp : 0 < logReference n)
    (large : 3 ≤ cutoff n) (li : 0 < x.1) (chart : Chart n) (mode : Bool) :
    norm n s terminal x chart mode ≤ 1 := by
  let M : ℝ := (2^x.1:ℕ)
  let C := nonemptyColumns n boundary terminal x
  let U (g : Bool×Bool) := sqrt (4*M*guardedEnergy n boundary (group n C g))
  have cap := CompleteSincShellTransport.guarded_groups_norm lp large li C
    ((filter_subset _ _).trans
      ((D9SplitChart.witnessed_low_subset n boundary terminal x).trans inter_subset_left))
  have one (g : Bool×Bool) :
      sqrt (4*M*guardedEnergy n boundary (passingCols n s terminal x chart g)) ≤ U g := by
    exact sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (JointPivotLowRows1000.cols_subset n s terminal x chart g) (fun _ _ _ => sq_nonneg _)) (by positivity))
  have uSum : U (false,mode)+U (true,mode) ≤ ∑ g : Bool×Bool,U g := by
    calc
      _ = ∑ g ∈ ({(false,mode),(true,mode)} : Finset (Bool×Bool)),U g := by simp
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sqrt_nonneg _)
  unfold norm
  apply (div_le_one (by norm_num : (0:ℝ)<1.644)).mpr
  exact (add_le_add (one (false,mode)) (one (true,mode))).trans (uSum.trans cap)

theorem norm_from_frozen {n s : ℕ} {terminal : ℕ → ℤ} {x : Cell} {mass : ℝ}
    (theta : Theta4) (height : 1000 ≤ height2 n) (large : 3 ≤ cutoff n)
    (choices : admissibleTerminal n terminal) (li : 0 < x.1) (chart : Chart n)
    (retained : PivotRectangleSupport.RetainsTests n s boundary terminal x (nonemptyCuts (chart x s)))
    (mode : Bool) :
    let k := shortLossSlot n x mode
    let l := areaLossSlot n x
    k < JointPivotSmoothRatio1000.shortLimit mode → rawMass mode k l ≤ mass →
    norm n s terminal x chart mode ≤ min 1
      ((0.896*sqrt (4*ordinaryMoment mode k l mass)+sqrt (markedMoment mode k l mass))/1.644) := by
  intro k l small massBound
  have h := JointPivotColumnBand1000.height_floor height
  have legal := JointPivotColumnBand1000.lower_rate_at_short_slot mode small l
  have ⟨plain,tagged⟩ := JointPivotColumnBand1000.frozen_energies theta height large choices chart retained mode
    legal massBound
  refine le_min (norm_le_one (by linarith only [h]) large li chart mode) ?_
  unfold norm
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have p := sqrt_le_sqrt plain
  have m := sqrt_le_sqrt tagged
  refine add_le_add (p.trans_eq ?_) m
  rw [show 4*0.896^2*ordinaryMoment mode k l mass=
    0.896^2*(4*ordinaryMoment mode k l mass) by ring,
    sqrt_mul (sq_nonneg (0.896:ℝ)),sqrt_sq (by norm_num : (0:ℝ)≤0.896)]

theorem weight_le_rho {n s : ℕ} {terminal : ℕ → ℤ} {x : Cell}
    (height : 1000 ≤ height2 n) (large : 3 ≤ cutoff n) (li : 0 < x.1)
    (chart : Chart n) (mode : Bool) :
    weight n s terminal x chart mode ≤ rho n x (false,mode) := by
  have L := JointPivotColumnBand1000.height_floor height
  unfold weight
  exact mul_le_of_le_one_left (JointPivotLowRows1000.rho_bounds n x (false,mode)).1
    (norm_le_one (by linarith only [L]) large li chart mode)

theorem weight_near_le {n s : ℕ} {terminal : ℕ → ℤ} {x : Cell} {mass density : ℝ}
    (theta : Theta4) (height : 1000 ≤ height2 n) (large : 3 ≤ cutoff n)
    (choices : admissibleTerminal n terminal) (li : 0 < x.1) (chart : Chart n)
    (retained : PivotRectangleSupport.RetainsTests n s boundary terminal x (nonemptyCuts (chart x s)))
    (mode : Bool) :
    let k := shortLossSlot n x mode
    let l := areaLossSlot n x
    k < shortLimit mode → rawMass mode k l ≤ mass → rho n x (false,mode) ≤ density →
    weight n s terminal x chart mode ≤ min 1
      ((0.896*sqrt (4*ordinaryMoment mode k l mass)+sqrt (markedMoment mode k l mass))/1.644)*density := by
  intro k l small massBound densityBound
  have h := norm_from_frozen theta height large choices li chart retained mode small massBound
  have n0 : 0 ≤ norm n s terminal x chart mode := by unfold norm; positivity
  exact mul_le_mul h densityBound (JointPivotLowRows1000.rho_bounds n x (false,mode)).1 (n0.trans h)

theorem raw_price_eq {n s : ℕ} {terminal : ℕ → ℤ} {x : Cell}
    (chart : Chart n) (hn : 2 ≤ n) :
    (∑ g : Bool×Bool,sqrt (((2^x.1:ℕ):ℝ)*guardedEnergy n boundary (passingCols n s terminal x chart g))*
      positiveFactor (2^x.1) (2^x.2) (reference n) (rho n x g)) =
      1.644*80*((weight n s terminal x chart false+weight n s terminal x chart true)*
        positiveDyad (height2 n) x) := by
  let h := height2 n
  have xp : 0 < reference n := by positivity
  have Xread : reference n = dyad h := by
    unfold h dyad
    rw [rpow_def_of_pos (by norm_num),mul_comm,height2_log,exp_log xp]
  have unit (q : ℝ) :
      positiveFactor (2^x.1) (2^x.2) (reference n) q = 160*q*positiveDyad h x := by
    have eq := axis_scaling x (a:=1/2) (b:=1) (c:=3/8) (h:=h)
    simp only [rpow_one,one_mul] at eq
    unfold positiveFactor positiveDyad
    rw [Xread,←eq]
    ring
  rw [←Finset.univ_product_univ,sum_product]
  simp only [weight,norm,unit]
  have card : (univ : Finset Bool) = {false,true} := by decide
  simp only [card,sum_insert (by decide : false ∉ ({true}:Finset Bool)),sum_singleton]
  have equalRho (mode : Bool) : rho n x (true,mode) = rho n x (false,mode) := rfl
  rw [equalRho false,equalRho true]
  simp_rw [mul_assoc (4:ℝ),sqrt_mul (by norm_num : (0:ℝ)≤4),show sqrt (4:ℝ)=2 by norm_num]
  ring

private theorem inactive_short {n s : ℕ} {terminal : ℕ → ℤ} {x : Cell}
    (height : 1000 ≤ height2 n) (large : 3 ≤ cutoff n) (choices : admissibleTerminal n terminal)
    (chart : Chart n) (retained : PivotRectangleSupport.RetainsTests n s boundary terminal x (nonemptyCuts (chart x s)))
    (mode : Bool) (bad : ¬(x.2:ℝ) ≤ (gap+center mode)*height2 n) :
    weight n s terminal x chart mode = 0 := by
  have empty (marked : Bool) : passingCols n s terminal x chart (marked,mode) = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨c,hc⟩
    obtain ⟨column,d,rowMem,pass⟩ := mem_filter.mp hc
    have passRow : d∈passingRows n s terminal x chart (marked,mode) :=
      mem_filter.mpr ⟨rowMem,c,column,pass⟩
    have nonneg := (JointPivotLowRows1000.passing_losses_nonneg height large choices chart retained
      (marked,mode) ⟨d,passRow⟩).1
    exact bad (sub_nonneg.mp nonneg)
  simp [weight,norm,empty,guardedEnergy]

/-- Pass the same fixed two-loss quotes through to the shifted physical
box sum. The geometric tails and the comparison fee are internal. -/
def low_positive_from_quotes {n A B : ℕ} {terminal : ℕ → ℤ} (theta : Theta4) (hn : 2 ≤ n)
    (height : 1000 ≤ height2 n) (large : 3 ≤ cutoff n) (choices : admissibleTerminal n terminal)
    (chart : Chart n) (retained : ∀ x s, PivotRectangleSupport.RetainsTests n s boundary terminal x
      (nonemptyCuts (chart x s)))
    (near : Bool → ℕ → ℕ → ℝ) (area : Bool → ℕ → ℝ)
    (near0 : ∀ mode k l, 0 ≤ near mode k l) (area0 : ∀ mode k, 0 ≤ area mode k)
    (cap : ∀ s x, x ∈ lowBoxes n terminal → ∀ mode,
      let k := shortLossSlot n x mode
      let l := areaLossSlot n x
      weight n s terminal x chart mode ≤
        if k < shortLimit mode then (if l < 24 then near mode k l else area mode k) else 1/2)
    (endpoint : JointPivotEndpoint1000.endpointCharge
      (crossedMoment 24 (shortLimit false) (near false) (area false) (1/2))
      (crossedMoment 24 (shortLimit true) (near true) (area true) (1/2)) ≤ 0.00312) :
    LowPositive n A B terminal chart := by
  let h := height2 n
  let K := lowBoxes n terminal
  let T (mode : Bool) := K.filter (fun x => (x.2:ℝ) ≤ (gap+center mode)*h)
  let C (mode : Bool) := crossedMoment 24 (shortLimit mode) (near mode) (area mode) (1/2)
  let r : ℝ := halfRadius (B-A)
  let V := Volume.sieveVolume (cutoff n)
  have L := JointPivotColumnBand1000.height_floor height
  have vol : 0.56 ≤ V*((31/250:ℝ)*logReference n) := by
    have raw := ShiftedAddresses.volume_lower theta (show 124 ≤ logReference n by linarith only [L])
    convert raw.le using 1
    norm_num
  have areaCap (x : Cell) (hx : x ∈ K) : (x.1:ℝ)+x.2 ≤ 0.55*h :=
    (OccupiedBoxGeometry.box_bounds_at (by linarith only [L] : 1 ≤ logReference n)
      (by norm_num [boundary]) choices
      (D9SplitChart.main_boxes_covered (mem_filter.mp hx).1)).2.2
  have C0 (mode : Bool) : 0 ≤ C mode := by
    unfold C crossedMoment
    apply add_nonneg
    · apply sum_nonneg
      intro k _
      unfold JointPivotLossMoment1077.areaMoment
      have d := (dyad_pos (-(1/2:ℝ)*(k:ℝ))).le
      apply mul_nonneg _ d
      exact add_nonneg (sum_nonneg (fun l _ => mul_nonneg (near0 mode k l) (dyad_pos _).le))
        (mul_nonneg (mul_nonneg (area0 mode k) (dyad_pos _).le) geometric_nonneg)
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) geometric_nonneg)
        (dyad_pos _).le) geometric_nonneg
  have moment (s : ℕ) (mode : Bool) :
      (∑ x∈K,weight n s terminal x chart mode*dyad ((x.1:ℝ)/2+x.2)) ≤
        dyad ((0.55*h+(gap+center mode)*h)/2)*C mode := by
    let f (x : Cell) := weight n s terminal x chart mode*dyad ((x.1:ℝ)/2+x.2)
    have parts : (∑ x∈K,f x) = ∑ x∈T mode,f x := by
      symm
      exact sum_subset (filter_subset _ _) (fun x hx outside => by
        have bad : ¬(x.2:ℝ) ≤ (gap+center mode)*height2 n :=
          fun ok => outside (mem_filter.mpr ⟨hx,ok⟩)
        simp [f,inactive_short height large choices chart (retained x s) mode bad])
    rw [parts]
    apply crossed_two_loss (T mode) (fun x hx => ⟨(mem_filter.mp hx).2,areaCap x (mem_filter.mp hx).1⟩)
      24 (shortLimit mode) (near mode) (area mode) (1/2) (fun x => weight n s terminal x chart mode)
      (near0 mode) (area0 mode) (by norm_num)
    intro x hx
    have nearCap := cap s x (mem_filter.mp hx).1 mode
    have order : 0.55*h-(x.2:ℝ)-(x.1:ℝ) = areaLoss h x := by unfold areaLoss; ring
    rw [order]
    exact nearCap
  refine ⟨fun s x g => passingRows n s terminal x chart g,fun s x g => passingCols n s terminal x chart g,
    fun _ x g => rho n x g,fun s x _ g => JointPivotMasks1000.rows_subset n s terminal x chart g,
    fun s x _ g => JointPivotLowRows1000.cols_subset n s terminal x chart g,
    fun _ _ _ g _ hd outside _ hc => JointPivotMasks1000.inactive chart g hd outside hc,
    fun _ _ _ g _ hc outside _ hd => JointPivotLowRows1000.inactive_col chart g hd hc outside,
    fun _ x _ g => JointPivotLowRows1000.rho_bounds n x g,?_,?_⟩
  · intro s x hx g
    exact JointPivotLowRows1000.harmonic_bound theta height large choices (mem_filter.mp hx).1 chart (retained x s) g
  · intro s
    have momentU := moment s false
    have momentC := moment s true
    rw [show (0.55*h+(gap+center false)*h)/2=0.355625*h by norm_num [center,gap,JointPivotUniformPhysical.center,JointPivotUniformPhysical.gap,degree,boundary]; ring] at momentU
    rw [show (0.55*h+(gap+center true)*h)/2=(26/75)*h by norm_num [center,gap,JointPivotUniformPhysical.center,JointPivotUniformPhysical.gap,degree,boundary]; ring] at momentC
    have raw :
        (∑ x∈K,∑ g : Bool×Bool,
          sqrt (((2^x.1:ℕ):ℝ)*guardedEnergy n boundary (passingCols n s terminal x chart g))*
            positiveFactor (2^x.1) (2^x.2) (reference n) (rho n x g)) ≤
        1.644*80*((∑ x∈K,weight n s terminal x chart false*positiveDyad h x)+
          ∑ x∈K,weight n s terminal x chart true*positiveDyad h x) := by
      simp only [raw_price_eq chart hn,add_mul,←sum_add_distrib,←mul_sum,h]
      exact le_rfl
    exact JointPivotEndpoint1000.paid_from_moments height (show 0 ≤ r by exact Nat.cast_nonneg _)
      vol (C0 false) (C0 true) K (fun x => weight n s terminal x chart false)
      (fun x => weight n s terminal x chart true) momentU momentC raw endpoint

#print axioms low_positive_from_quotes
#print axioms norm_from_frozen
#print axioms raw_price_eq

end
end OppermannP2.JointPivotActual1000
