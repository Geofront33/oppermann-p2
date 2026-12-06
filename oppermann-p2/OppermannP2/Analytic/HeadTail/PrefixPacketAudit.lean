import OppermannP2.Analytic.HeadTail.PrefixPhysicalAudit
import OppermannP2.Analytic.HeadTail.PrefixCouponAudit
import OppermannP2.Analytic.ScoreSieveWordMasksCoefficients

/-! Local coefficient and shift readback for the two-block prefix sieve. -/

namespace OppermannP2.PrefixPacket

open Finset ScoreSievePhysicalAxes ScoreSieveShiftedAssembly
open ScoreSieveWordMasks ScoreSievePhysicalPackets ScoreSievePhysical TentTailCount
open ScoreSievePrefixCoupon ScoreSieveCoprime
open EulerScoreLaw (charge delta law)
open LegendreP2.NestedGeometry («after»)
open LegendreP2.Comparison
open private front_gate_eligible common_of_shared_code
  from OppermannP2.Analytic.ScoreSieveWordMasksPacketGuard
open private word_mem from OppermannP2.Analytic.HeadTail.PrefixPhysicalAudit
open scoped Classical

noncomputable section
set_option maxHeartbeats 800000

/-- The original fibre coefficient, with its original two signs, equals the
single guarded seam on every genuine accepted shortest-prefix pair. -/
theorem local_weight_seam {n baseCap : ℕ} {terminal : ℕ → ℤ} {markCap : ℕ → ℕ}
    {target : ℝ} {a : MarkedAxes}
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (loc : PrefixPhysical.LocalPair n terminal baseCap markCap target a)
    (nr : primeWord a.2.1 ≠ []) :
    let X := reference n
    let key := actualKey terminal
    let r := primeWord a.2.1
    let c := primeWord a.2.2
    (weightAt X (PrefixPhysical.prefixSelector target) key a : ℂ) =
      (markCoefficient X a.1 : ℂ) * (-1:ℂ)^r.length * (-1:ℂ)^c.length *
        seamWeight (top key c) (bot key r) (guardedTie terminal r c (bot key r) (top key c)) := by
  dsimp only
  let d := a.2.1 ∪ a.2.2
  let key := actualKey terminal
  let r := primeWord a.2.1
  let c := primeWord a.2.2
  let counts := rowCounts (PrefixPhysical.prefixSelector target) key a.1 d
  have mem := (PrefixPhysical.support_iff_local choices).mpr loc
  obtain ⟨_, ord, dis, ordered, _, _⟩ := loc
  have fibre : r.toFinset ∈ rows d key counts := by
    have axesMem := (mem_supportAt.mp mem).2.2
    simp only [axes, mem_image] at axesMem
    obtain ⟨u, hu, he⟩ := axesMem
    have eq : u = a.2.1 := congrArg Prod.fst he
    rw [eq] at hu
    simpa only [r, primeWord_toFinset] using hu
  have hd : d\r.toFinset = c.toFinset := by
    dsimp only [r,c]
    rw [primeWord_toFinset,primeWord_toFinset]
    ext q
    simp only [d, mem_sdiff, mem_union]
    constructor
    · rintro ⟨hr | hc, hn⟩
      · exact (hn hr).elim
      · exact hc
    · intro hc
      exact ⟨Or.inr hc, fun hr => Finset.disjoint_left.mp dis hr hc⟩
  have rs (q : ℕ) (hq : q ∈ r ++ c) : q ∈ ordinarySet (reference n) := by
    apply ord
    simpa only [r,c,List.mem_append, word_mem, mem_union] using hq
  have pr (q : ℕ) (hq : q ∈ r ++ c) : q.Prime ∧ 3 ≤ q := by
    have ho := mem_ordinarySet.mp (rs q hq)
    exact ⟨ho.1,ho.2.1⟩
  have choice (q : ℕ) (hq : q ∈ r ++ c) := choices q (rs q hq)
  have pos := key_bottom_pos nr (fun q hq => (pr q (List.mem_append_left _ hq)).2)
    (fun q hq => choice q (List.mem_append_left _ hq))
  have dis' : Disjoint r.toFinset c.toFinset := by simpa only [r,c,primeWord_toFinset] using dis
  have gate := front_coefficient (terminal := terminal) fibre hd ordered nr pos dis' pr choice
  have cr : r.length = a.2.1.card := length_sort _
  have cc : c.length = a.2.2.card := length_sort _
  change _ = (markCoefficient (reference n) a.1 : ℂ) * (-1:ℂ)^r.length * (-1:ℂ)^c.length *
    seamWeight (top key c) (bot key r) (guardedTie terminal r c (bot key r) (top key c))
  rw [gate, cr, cc, weightAt]
  simp only [key,d,counts,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one]
  rw [card_union_of_disjoint dis, pow_add]
  ring

/-- A nonzero prefold seam already enforces the wheel's common-key
eligibility. This is independent of the specific row selector. -/
theorem front_common_keys {n m c : ℕ} {terminal : ℕ→ℤ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 1000≤logReference n)
    (hr : rowOK n m) (hc : 0<c)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w>0, (terminal p,w) ∈ law p)
    (nonzero : frontGate n terminal m c ≠ 0) :
    CommonKeys terminal m c :=
  common_of_shared_code hr hc choices (front_gate_eligible theta height hr choices nonzero)

/-- A shared prime at a nonidentity fold forces the only seam to use
its equality term. All score and bin coordinates are read before folding. -/
theorem front_gate_nonidentity_fold {n m c e : ℕ} {terminal : ℕ→ℤ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 1000≤logReference n)
    (hr : rowOK n m) (hc : 0<c)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w>0, (terminal p,w) ∈ law p)
    (nontrivial : 1<e) (hm : e∣m) (hn : e∣c) :
    let key := actualKey terminal
    let l := bot key (rowWord m)
    let r := top key (columnWord n c)
    frontGate n terminal m c = (bit (l=r):ℂ) *
      guardedTie terminal (rowWord m) (columnWord n c) l r := by
  dsimp only
  let key := actualKey terminal
  let l := bot key (rowWord m)
  let r := top key (columnWord n c)
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (show e ≠ 1 from by omega)
  have qr : q ∈ rowWord m := mem_row_word.mpr (hq.mem_primeFactors (hd.trans hm) hr.1.ne')
  have qo := row_word_prime hr qr
  have qc : q ∈ columnWord n c := mem_col_word.mpr ⟨hq.mem_primeFactors (hd.trans hn) hc.ne',qo⟩
  have noStrict : ¬ r<l := by
    intro hh
    have nr : rowWord m ≠ [] := List.ne_nil_of_mem qr
    have nc : columnWord n c ≠ [] := List.ne_nil_of_mem qc
    have os : (rowWord m).Pairwise (fun p q => key q ≤ key p) :=
      key_order_of_prime_order choices (fun _ => row_word_prime hr) (pairwise_sort _ _)
    have oc : (columnWord n c).Pairwise (fun p q => key q ≤ key p) :=
      key_order_of_prime_order choices (fun _ h => (mem_col_word.mp h).2) (pairwise_sort _ _)
    have hordered := (front_order nr os oc).2 hh.le
    have hshared : Shared key (rowWord m) (columnWord n c) (key q) := ⟨⟨q,qr,rfl⟩,⟨q,qc,rfl⟩⟩
    obtain ⟨u,v⟩ := (shared_front hordered nr nc).mp hshared
    exact hh.ne (v.symm.trans u)
  rw [front_gate_unclipped theta height hr choices]
  change seamWeight r l (guardedTie terminal (rowWord m) (columnWord n c) l r) =
    (bit (l=r):ℂ)*guardedTie terminal (rowWord m) (columnWord n c) l r
  by_cases heq : r=l
  · simp only [seamWeight,bit,ite_eq_right noStrict,ite_eq_left heq,ite_eq_left heq.symm,zero_add]
  · have hinv : l≠r := Ne.symm heq
    simp only [seamWeight,bit,ite_eq_right noStrict,ite_eq_right heq,ite_eq_right hinv,zero_add]

/-- Rename the empty suffix rank by a negative sentinel. It then really
imposes no condition for any allowed common level shift. -/
def suffixRead (bound : ℕ) (terminal : ℕ → ℤ) (parity : Bool) (xs : List ℕ) : ℤ :=
  let q := rank terminal charge parity xs
  if q = 0 then -(bound : ℤ) else q

theorem average_front_levels {n m c cap W bound : ℕ}
    {terminal : ℕ → ℤ} {checked parity : Bool}
    (fits : cap ≤ levelMax n)
    (hshift : 2*(W-1)≤cap)
    (bParity : «after» checked (rowWord m) = parity)
    (hscores : ∀ p ∈ rowWord m ++ columnWord n c, 0 ≤ charge p ∧ 0 ≤ terminal p)
    (hbound : score charge (rowWord m) ≤ bound) :
    (W:ℂ)⁻¹^2 * ∑ u ∈ range W, ∑ v ∈ range W,
       frontLevels n terminal checked parity (fun _ => cap-(u+v)) m c =
      (cdf W ((cap:ℤ)-max (rank terminal charge checked (rowWord m) : ℤ)
        ((score charge (rowWord m):ℤ)+suffixRead bound terminal parity (columnWord n c))) : ℂ) := by
  rw [cdf_double]
  congr 1
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro v hv
  have us := mem_range.mp hu
  have vs := mem_range.mp hv
  have legal : u+v≤cap := by omega
  have localFits : cap-(u+v)≤levelMax n := (Nat.sub_le ..).trans fits
  unfold frontLevels prefixMask middleMask
  rw [levelMask_front localFits bParity hscores]
  have eq := PrefixPhysical.shifted_two_ranks (checked:=checked) (level:=cap) (shift:=u+v) legal hscores hbound
  simp only [bParity] at eq
  have same : (LegendreP2.NestedWeights.accepted
      (fun l q => l - charge q) (fun l q => terminal q < l)
      ((cap - (u+v) : ℕ) : ℤ) checked (rowWord m ++ columnWord n c)) ↔
     (u:ℤ)+v ≤ (cap:ℤ)-max (rank terminal charge checked (rowWord m):ℤ)
        ((score charge (rowWord m):ℤ)+suffixRead bound terminal parity (columnWord n c)) := by
    rw [eq]
    dsimp only [suffixRead]
    push_cast
    omega
  by_cases h : (u:ℤ)+v ≤ (cap:ℤ)-max (rank terminal charge checked (rowWord m):ℤ)
      ((score charge (rowWord m):ℤ)+suffixRead bound terminal parity (columnWord n c))
  · rw [bit, ite_eq_left (same.mpr h), ite_eq_left h]
  · rw [bit, ite_eq_right (fun p => h (same.mp p)), ite_eq_right h]

/-- A pointwise rewrite needs to hold only on the folding rectangle. -/
theorem bounded_extOn {α β : Type*} {A : Finset α} {B : Finset β}
    {F G : α → β → ℂ} {S : ℝ}
    (h : Bounded A B F S) (eq : ∀ i ∈ A, ∀ j ∈ B, F i j = G i j) :
    Bounded A B G S := by
  intro u v hu hv
  have hEq : (∑ i ∈ A, ∑ j ∈ B, u i * v j * F i j) =
      ∑ i ∈ A, ∑ j ∈ B, u i * v j * G i j := by
    exact sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => by rw [eq i hi j hj]))
  rw [← hEq]
  exact h u v hu hv


/-- The crossed prefix uses just the existing one-seam gate. -/
theorem front_gate_transport {α β : Type*} {I : Finset α} {J : Finset β}
    {n : ℕ} {terminal : ℕ → ℤ} {K : α → β → ℂ} {S : ℝ}
    (height : 1000≤logReference n) (hS : 0≤S)
    (readRow : α→ℕ) (readCol : β→ℕ)
    (hK : Bounded I J K S) :
    Bounded I J (fun i j => frontGate n terminal (readRow i) (readCol j)*K i j)
      ((ScoreSieveWordMasks.comparisonCost (1104*logReference n)+1)*S) := by
  let _ : NeZero (addrSize n) := ⟨(addrSize_pos height).ne'⟩
  let key := actualKey terminal
  let left (i : α) := clipped n (bot key (rowWord (readRow i)))
  let right (j : β) := clipped n (top key (columnWord n (readCol j)))
  exact transport_seam_eligible hK hS (padding height) left right
    (fun _ => clipped_lt height _) (fun _ => clipped_lt height _)
    (fun a => binArg terminal (rowWord (readRow a)) (bot key (rowWord (readRow a))))
    (fun b => binArg terminal (columnWord n (readCol b)) (top key (columnWord n (readCol b))))
    (fun a => CodeEligible terminal (bot key (rowWord (readRow a))))

/-- The gate on folded quotients has unit cost. Rows and columns are
decoded at the pre-fold products, so the same realization is read on
the two axes when a prime is copied. -/
theorem front_gate_on_divided_axes {n e : ℕ} {terminal : ℕ → ℤ}
    {rows columns : Finset ℕ} {K : ℕ → ℕ → ℂ} {S : ℝ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 1000≤logReference n)
    (he : 1<e)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w>0, (terminal p,w) ∈ law p)
    (rowPos : ∀ m ∈ rows, rowOK n m) (colPos : ∀ c ∈ columns, 0<c)
    (hK : Bounded (dividedAxis rows e) (dividedAxis columns e) K S) :
    Bounded (dividedAxis rows e) (dividedAxis columns e)
      (fun a b => frontGate n terminal (e*a) (e*b)*K a b) S := by
  let _ : NeZero (addrSize n) := ⟨(addrSize_pos height).ne'⟩
  let key := actualKey terminal
  let left (a : ℕ) := clipped n (bot key (rowWord (e*a)))
  let right (b : ℕ) := clipped n (top key (columnWord n (e*b)))
  let nleft (a : ℕ) := binRank key (rowWord (e*a)) (left a)
  let nright (b : ℕ) := binRank key (columnWord n (e*b)) (right b)
  have f := transport_tied_fold hK left right
    (fun _ => clipped_lt height _) (fun _ => clipped_lt height _)
    nleft nright (fun a => CodeEligible terminal (left a))
  apply bounded_extOn f
  intro a ha b hb
  have hp : 0<e := by omega
  have ro := rowPos (e*a) ((mem_dividedAxis hp).mp ha)
  have co := colPos (e*b) ((mem_dividedAxis hp).mp hb)
  have keyBound (p : ℕ) (mem : p ∈ ordinarySet (reference n)) : key p < addrSize n :=
    actual_key_lt theta height (fun q hq => choices q (List.mem_toFinset.mpr hq)) mem
  have lread : left a = bot key (rowWord (e*a)) := by
    unfold left
    rw [clipped_bot_eq (fun p hp => keyBound p (row_word_prime ro hp))]
  have rread : right b = top key (columnWord n (e*b)) := by
    unfold right
    rw [clipped_top_eq (fun p hp => keyBound p (mem_col_word.mp hp).2)]
  have eq := front_gate_nonidentity_fold theta height ro co choices he
    (show e ∣ e*a from dvd_mul_right ..) (show e ∣ e*b from dvd_mul_right ..)
  simp only [nleft,nright,lread,rread,eq,guardedTie]
  ring

/-- A true nonidentity marked fold has the marked coupon price with no
order comparison fee. The spectral kernel uses quotient coordinates
while the exact sieve coefficient reads the original physical factors. -/
theorem marked_on_divided_axes {n e W bound lo span : ℕ} {terminal : ℕ → ℤ}
    {rows columns : Finset ℕ} {K : ℕ → ℕ → ℂ} {S : ℝ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 1000≤logReference n)
    (hW : 0<W) (he : 1<e) (hS : 0≤S)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w>0, (terminal p,w) ∈ law p)
    (rowPos : ∀ m ∈ rows, rowOK n m) (colPos : ∀ c ∈ columns, 0<c)
    (parity : Bool) (cap : ℕ→ℤ)
    (rankTop : ∀ m∈rows, rank terminal charge true (rowWord m)+1 < addrSize n)
    (spanFit : ∀ m∈rows, lo ≤ score charge (rowWord m) ∧ score charge (rowWord m) ≤ lo+span)
    (hK : Bounded (dividedAxis rows e) (dividedAxis columns e) K S) :
    Bounded (dividedAxis rows e) (dividedAxis columns e)
      (fun a b =>
        (cdf W (cap (e*b) - max (rank terminal charge true (rowWord (e*a)) : ℤ)
          ((score charge (rowWord (e*a)) : ℤ) +
            suffixRead bound terminal parity (columnWord n (e*b)))) : ℂ) *
          (frontGate n terminal (e*a) (e*b)*K a b))
      (ScoreSieveWordMasks.comparisonCost (1104*logReference n) * (1+(span:ℝ)/W)*S) := by
  let d := addrSize n
  have hd : 0<d := addrSize_pos height
  let _ : NeZero d := ⟨hd.ne'⟩
  have hD2 : 2 ≤ d := by
    have h := size_ok height
    dsimp only [d]
    omega
  let R (a : ℕ) := min (d-2) (rank terminal charge true (rowWord (e*a)))
  let P (a : ℕ) := min span (score charge (rowWord (e*a))-lo)
  let C (b : ℕ) := suffixRead bound terminal parity (columnWord n (e*b))
  let cd (b : ℕ) := cap (e*b)
  have fit (a : ℕ) : P a ≤ span := min_le_left .. 
  have rankFits (a : ℕ) : R a+1<d := by
    have h : R a ≤ d-2 := min_le_left ..
    omega
  have gate := front_gate_on_divided_axes theta height he choices rowPos colPos hK
  have f := transport_marked gate hS (padding height).large
    (show d=⌈1104*logReference n⌉₊ from rfl) W hW (lo:ℤ) span P R fit rankFits C cd
  apply bounded_extOn f
  intro a ha b hb
  have hp : 0<e := by omega
  have hm := (mem_dividedAxis hp).mp ha
  have fitP := spanFit (e*a) hm
  have Pread : (lo:ℤ) + P a = (score charge (rowWord (e*a)) : ℤ) := by
    unfold P
    rw [min_eq_right (by omega)]
    omega
  have Rread : R a = rank terminal charge true (rowWord (e*a)) := by
    unfold R
    rw [min_eq_right (by have hh := rankTop (e*a) hm; dsimp only [d]; omega)]
  simp only [Rread, Pread,C,cd]

/-- The corresponding base-level fold gives only the CDF coupon price
once the prefix-level test is automatic. -/
theorem base_on_divided_axes {n e W bound lo span : ℕ} {terminal : ℕ → ℤ}
    {rows columns : Finset ℕ} {K : ℕ → ℕ → ℂ} {S : ℝ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 1000≤logReference n)
    (hW : 0<W) (he : 1<e)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w>0, (terminal p,w) ∈ law p)
    (rowPos : ∀ m ∈ rows, rowOK n m) (colPos : ∀ c ∈ columns, 0<c)
    (parity : Bool) (cap : ℤ)
    (spanFit : ∀ m∈rows, lo ≤ score charge (rowWord m) ∧ score charge (rowWord m) ≤ lo+span)
    (hK : Bounded (dividedAxis rows e) (dividedAxis columns e) K S) :
    Bounded (dividedAxis rows e) (dividedAxis columns e)
      (fun a b =>
        (cdf W (cap - ((score charge (rowWord (e*a)) : ℤ) +
            suffixRead bound terminal parity (columnWord n (e*b)))) : ℂ) *
          (frontGate n terminal (e*a) (e*b)*K a b))
      ((1+(span:ℝ)/W)*S) := by
  let P (a : ℕ) := min span (score charge (rowWord (e*a))-lo)
  let C (b : ℕ) := suffixRead bound terminal parity (columnWord n (e*b))
  have fit (a : ℕ) : P a ≤ span := min_le_left .. 
  have gate := front_gate_on_divided_axes theta height he choices rowPos colPos hK
  have f := transport_base gate W hW (lo:ℤ) span P fit C (fun _ => cap)
  apply bounded_extOn f
  intro a ha b hb
  have hp : 0<e := by omega
  have hm := (mem_dividedAxis hp).mp ha
  have fitP := spanFit (e*a) hm
  have Pread : (lo:ℤ) + P a = (score charge (rowWord (e*a)) : ℤ) := by
    unfold P
    rw [min_eq_right (by omega)]
    omega
  simp only [Pread,C]

/-- The canonical selector is a row-local shortest crossing, or a row
below the crossing target with no ordinary factors in the column. -/
theorem selector_local {target : ℝ} (ht : 0<target) (r c : List ℕ) :
    PrefixSplit.takeTo target ((r++c).map PrefixPhysical.cost) = r.map PrefixPhysical.cost ↔
      (((r.map PrefixPhysical.cost).dropLast.sum < target ∧ target ≤ (r.map PrefixPhysical.cost).sum) ∨
        ((r.map PrefixPhysical.cost).sum < target ∧ c=[])) := by
  rw [List.map_append]
  have nonneg : ∀ x ∈ r.map PrefixPhysical.cost, 0 ≤ x := by
    intro x hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    unfold PrefixPhysical.cost charge
    push_cast
    positivity
  rw [PrefixSplit.prefix_eq_iff nonneg]
  constructor
  · rintro (⟨hr,hc⟩ | ⟨_, hn⟩ | ⟨pre,p,hword,below,above⟩)
    · exact Or.inr ⟨hr, by simpa using hc⟩
    · exact (ht.not_ge hn).elim
    · apply Or.inl
      simpa only [hword, List.dropLast_concat] using And.intro below above
  · rintro (⟨below,above⟩ | ⟨below,hc⟩)
    · let word := r.map PrefixPhysical.cost
      have nw : word ≠ [] := by
        intro hh
        change target ≤ word.sum at above
        rw [hh, List.sum_nil] at above
        exact ht.not_ge above
      refine Or.inr (Or.inr ⟨word.dropLast,word.getLast nw,?_,below,above⟩)
      exact (List.dropLast_concat_getLast nw).symm
    · exact Or.inl ⟨below, by simp [hc]⟩

/-- An automatic prefix test can be removed after averaging. -/
theorem cdf_remove_prefix (W : ℕ) (cap pre rest : ℤ)
    (always : (2*(W-1):ℕ) ≤ cap-pre) :
    cdf W (cap-max pre rest) = cdf W (cap-rest) := by
  have filterEq : (pairSet W).filter (fun s => shiftVal s ≤ cap-max pre rest) =
      (pairSet W).filter (fun s => shiftVal s ≤ cap-rest) := by
    ext s
    simp only [mem_filter]
    constructor
    · rintro ⟨hs,le⟩
      exact ⟨hs, by have h := le_max_right pre rest; omega⟩
    · rintro ⟨hs, le⟩
      obtain ⟨hu,hv⟩ := mem_product.mp hs
      have u := mem_range.mp hu
      have v := mem_range.mp hv
      have hsh : shiftVal s ≤ ((2*(W-1):ℕ):ℤ) := by unfold shiftVal; omega
      refine ⟨hs,?_⟩
      rw [le_sub_comm, max_le_iff]
      exact ⟨by omega, by omega⟩
  simp only [cdf,filterEq]

/-- The column sign and the base/mark split agree with the original
mark coefficient whenever the decoded mark is admissible. -/
theorem column_signed_factor {n c : ℕ} (hc : columnOK c)
    (membership : mark n c ∈ allMarks (reference n)) :
    (baseFactor n c True+markedFactor n c True : ℝ) =
      markCoefficient (reference n) (mark n c)*(-1:ℝ)^(columnWord n c).length := by
  by_cases h : mark n c=1
  · have hn : 1 ∉ ScoreSievePhysical.markedPrimes (logReference n) := unit_not_marked _
    simp [baseFactor,markedFactor,markCoefficient,hc,h,hn]
  · have hm : mark n c ∈ ScoreSievePhysical.markedPrimes (logReference n) := by
      exact (mem_insert.mp membership).resolve_left h
    have he : Real.log (reference n) = logReference n := rfl
    simp only [baseFactor,markedFactor,markCoefficient,hc,h,hm,he,true_and,and_true,
      ite_eq_left,ite_false,zero_add]

/-- On a genuine physical pair, the actual sign/mark factors used by the
rectangle transport recover the original signed fibre coefficient. -/
theorem normalized_physical_weight {n m c baseCap : ℕ}
    {terminal : ℕ → ℤ} {markCap : ℕ → ℕ} {target : ℝ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 1000≤logReference n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (hr : rowOK n m) (hc : columnOK c)
    (loc : PrefixPhysical.LocalPair n terminal baseCap markCap target
      (decode (ordinarySet (reference n)) (m,c))) (empty : rowWord m ≠ []) :
    (weightAt (reference n) (PrefixPhysical.prefixSelector target) (actualKey terminal)
      (decode (ordinarySet (reference n)) (m,c)) : ℂ) =
      (rowFactor n m True : ℂ)*(baseFactor n c True+markedFactor n c True : ℝ)*
        frontGate n terminal m c := by
  have weight := local_weight_seam choices loc empty
  have membership : mark n c ∈ allMarks (reference n) := loc.1
  have cols := column_signed_factor hc membership
  rw [cols, rowFactor, ite_eq_left ⟨hr,trivial⟩, front_gate_unclipped theta height hr choices]
  rw [weight]
  dsimp only [rowWord,columnWord,mark,decode,primeWord]
  push_cast
  ring

/-- Removing the disjointness guard amounts to the coprimality guard on
the actual physical products. The mark is outside the ordinary row. -/
theorem decoded_disjoint_iff {n m c : ℕ} (hr : rowOK n m) (hc : 0<c) :
    Disjoint (decode (ordinarySet (reference n)) (m,c)).2.1
        (decode (ordinarySet (reference n)) (m,c)).2.2 ↔ m.Coprime c := by
  change Disjoint m.primeFactors (c.primeFactors ∩ ordinarySet (reference n)) ↔ _
  rw [←Nat.disjoint_primeFactors hr.1.ne' hc.ne']
  constructor
  · intro h
    rw [disjoint_left] at h ⊢
    intro p hm hc'
    exact h hm (mem_inter.mpr ⟨hc',hr.2.2 hm⟩)
  · intro h
    rw [disjoint_left] at h ⊢
    intro p hm hc'
    exact h hm (mem_inter.mp hc').1

/-- The finite Möbius expansion of the exact one-seam packet. The kernel
can include all remaining level, selector, mark, sign and interval terms. -/
theorem front_sum_folded {n bound : ℕ} {terminal : ℕ→ℤ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 1000≤logReference n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w>0, (terminal p,w) ∈ law p)
    (rows columns : Finset ℕ)
    (rowPos : ∀ m∈rows, rowOK n m) (rowBound : ∀ m∈rows, m≤bound)
    (colPos : ∀ c∈columns, 0<c) (F : ℕ→ℕ→ℝ) :
    (∑ m ∈ rows, ∑ c ∈ columns, if m.Coprime c then (frontGate n terminal m c).re * F m c else 0) =
      ∑ e ∈ (range (bound+1)).filter eligible, (ArithmeticFunction.moebius e:ℝ) *
        ∑ a ∈ dividedAxis rows e, ∑ b ∈ dividedAxis columns e,
          (frontGate n terminal (e*a) (e*b)).re*F (e*a) (e*b) := by
  apply sum_folded (terminal:=terminal) rows columns bound
    (fun m hm => ⟨(rowPos m hm).1,rowBound m hm⟩)
  intro m hm c hc nonzero
  apply front_common_keys theta height (rowPos m hm) (colPos c hc) choices
  intro zero
  exact nonzero (by simp [zero])

/-- A column with no ordinary primes is exactly its mark (or 1). -/
theorem column_only_mark {n m c : ℕ} (hr : rowOK n m) (hc : columnOK c)
    (noOrdinary : columnWord n c=[]) : mark n c=c := by
  let a := decode (ordinarySet (reference n)) (m,c)
  have empty : a.2.2=∅ := by
    change c.primeFactors ∩ ordinarySet (reference n) = ∅
    have h := primeWord_toFinset (c.primeFactors ∩ ordinarySet (reference n))
    change (columnWord n c).toFinset = _ at h
    rw [noOrdinary,List.toFinset_nil] at h
    exact h.symm
  have enc := (PrefixPhysical.encode_decode_iff_squarefree (ordinarySet (reference n)) (m,c)).mpr
    ⟨hr.2.1,hc.2⟩
  have result := congrArg Prod.snd enc
  change mark n c * product a.2.2 = c at result
  rwa [empty, show product ∅ = 1 by simp [product], mul_one] at result

/-- An uncrossed column has no ordinary prime, so the original fibre
factor is one, also for the empty row m=1. The endpoint order gate is
therefore the identity in this branch. -/
theorem uncrossed_physical_weight {n m c baseCap : ℕ}
    {terminal : ℕ → ℤ} {markCap : ℕ → ℕ} {target : ℝ}
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (hr : rowOK n m) (hc : columnOK c)
    (loc : PrefixPhysical.LocalPair n terminal baseCap markCap target
      (decode (ordinarySet (reference n)) (m,c)))
    (noOrdinary : columnWord n c=[]) :
    weightAt (reference n) (PrefixPhysical.prefixSelector target) (actualKey terminal)
        (decode (ordinarySet (reference n)) (m,c)) =
      rowFactor n m True*(baseFactor n c True+markedFactor n c True) ∧
    m.Coprime c := by
  let a := decode (ordinarySet (reference n)) (m,c)
  have empty : a.2.2=∅ := by
    change c.primeFactors ∩ ordinarySet (reference n) = ∅
    have h := primeWord_toFinset (c.primeFactors ∩ ordinarySet (reference n))
    change (columnWord n c).toFinset = _ at h
    rw [noOrdinary,List.toFinset_nil] at h
    exact h.symm
  have mem := (PrefixPhysical.support_iff_local choices).mpr loc
  have eq := weight_at_factorized mem
  have cols := column_signed_factor hc (show mark n c ∈ allMarks (reference n) from loc.1)
  change (decode (ordinarySet (reference n)) (m,c)).2.2 = ∅ at empty
  constructor
  · simp only [empty, card_empty, pow_zero, image_empty, inter_empty, prod_empty, mul_one] at eq
    rw [eq, cols, rowFactor, ite_eq_left ⟨hr,trivial⟩, noOrdinary, List.length_nil, pow_zero,
      mul_one]
    have hlen : (rowWord m).length = a.2.1.card := length_sort _
    rw [hlen]
    exact mul_comm _ _
  · apply (decoded_disjoint_iff hr hc.1).mp
    simpa only [empty] using (disjoint_empty_right (decode (ordinarySet (reference n)) (m,c)).2.1)

#print axioms local_weight_seam
#print axioms front_common_keys
#print axioms front_gate_nonidentity_fold
#print axioms average_front_levels
#print axioms front_gate_transport
#print axioms front_gate_on_divided_axes
#print axioms marked_on_divided_axes
#print axioms base_on_divided_axes
#print axioms selector_local
#print axioms cdf_remove_prefix
#print axioms normalized_physical_weight
#print axioms decoded_disjoint_iff
#print axioms front_sum_folded
#print axioms column_only_mark
#print axioms uncrossed_physical_weight

end

end OppermannP2.PrefixPacket
