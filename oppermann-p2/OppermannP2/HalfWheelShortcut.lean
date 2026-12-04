import OppermannP2.HalfWheel
import OppermannP2.HalfBlock
import LegendreP2.Elementary

/-! The D1 shortcut used by the physical cofactor table. Its period-six
bounds and one-prime update adapt LegendreP2.DyadicFineSeed (Apache-2.0). -/

namespace OppermannP2.HalfWheelShortcut

open Finset LegendreP2 LegendreP2.Greaves.Wheel
open LegendreP2.BlockSieve (Rough Survives V V_pos)

private theorem radius_pos {n : ℕ} (hn : 2 ≤ n) : 0 < (halfRadius n : ℝ) := by
  exact_mod_cast (show 0 < halfRadius n by unfold halfRadius; omega)

private noncomputable def integerTent (n left : ℕ) (m : ℤ) : ℝ :=
  max 0 (1 - |(m : ℝ) - (left + halfRadius n : ℕ)| / (halfRadius n : ℝ))

private theorem integerTent_zero {n left : ℕ} {m : ℤ}
    (hr : 0 < (halfRadius n : ℝ))
    (outside : ¬ ((left : ℤ) < m ∧ m < left + 2 * (halfRadius n : ℤ))) :
    integerTent n left m = 0 := by
  unfold integerTent
  apply max_eq_left
  have far : (halfRadius n : ℝ) ≤ |(m : ℝ) - (left + halfRadius n : ℕ)| := by
    push_cast
    by_cases below : m ≤ (left : ℤ)
    · have lo : (m : ℝ) ≤ left := by exact_mod_cast below
      linarith [neg_le_abs ((m : ℝ) - ((left : ℝ) + halfRadius n))]
    · have above : (left : ℤ) + 2 * (halfRadius n : ℤ) ≤ m := by omega
      have hi : (left : ℝ) + 2 * (halfRadius n : ℝ) ≤ m := by exact_mod_cast above
      linarith [le_abs_self ((m : ℝ) - ((left : ℝ) + halfRadius n))]
  exact sub_nonpos.mpr ((le_div_iff₀ hr).mpr (by simpa using far))

private def wheelPoint (d k : ℕ) (j : ℤ) : ℤ := (j * 6 + k) * d

private theorem in_wheel_class {d k m : ℕ} (hd : 0 < d) (hk : k < 6) :
    (m : ℤ) ∈ Set.range (wheelPoint d k) ↔ d ∣ m ∧ m / d % 6 = k := by
  constructor
  · rintro ⟨j, hj⟩
    have nonneg : 0 ≤ j := by
      by_contra! h
      have upper : (j * 6 + k : ℤ) < 0 := by omega
      have dp : (0 : ℤ) < d := by exact_mod_cast hd
      have neg := mul_neg_of_neg_of_pos upper dp
      change (j * 6 + k) * d = (m : ℤ) at hj
      omega
    lift j to ℕ using nonneg
    change ((j : ℤ) * 6 + k) * d = (m : ℤ) at hj
    have hm : (j * 6 + k) * d = m := by exact_mod_cast hj
    subst m
    simp [Nat.mul_div_cancel _ hd, Nat.add_mod, Nat.mod_eq_of_lt hk]
  · rintro ⟨hm, hk'⟩
    refine ⟨(m / d / 6 : ℕ), ?_⟩
    have rem := Nat.mod_add_div (m / d) 6
    rw [hk'] at rem
    have point : (m / d / 6 * 6 + k) * d = m := by
      rw [show m / d / 6 * 6 + k = m / d by
        simpa [Nat.add_comm, Nat.mul_comm] using rem]
      exact Nat.div_mul_cancel hm
    unfold wheelPoint
    exact_mod_cast point

private theorem wheel_class_sum {n left d k : ℕ}
    (hr : 0 < (halfRadius n : ℝ)) (hd : 0 < d) (hk : k < 6) :
    (∑' j : ℤ, integerTent n left (wheelPoint d k j)) =
      ∑ m ∈ SieveMass.halfInterval n left,
        if d ∣ m ∧ m / d % 6 = k then halfTent n left m else 0 := by
  classical
  let f (m : ℤ) := if m ∈ Set.range (wheelPoint d k) then integerTent n left m else 0
  have dz : 0 < (d : ℤ) := by exact_mod_cast hd
  have injective : Function.Injective (wheelPoint d k) := by
    intro i j h
    unfold wheelPoint at h
    exact mul_right_cancel₀ (by decide : (6 : ℤ) ≠ 0)
      (add_right_cancel (mul_right_cancel₀ dz.ne' h))
  have support : Function.support f ⊆ Set.range (wheelPoint d k) := by
    intro m hm
    by_contra! h
    exact hm (ite_eq_right h)
  have naturalSupport : Function.support f ⊆ Set.range (fun m : ℕ => (m : ℤ)) := by
    intro m hm
    refine ⟨m.toNat, Int.toNat_of_nonneg ?_⟩
    by_contra! h
    have zero := integerTent_zero (n := n) (left := left) (m := m) hr (by omega)
    exact hm (by simp [f, zero])
  calc
    _ = ∑' j : ℤ, f (wheelPoint d k j) := by
      apply tsum_congr
      intro j
      simp [f]
    _ = ∑' j : ℤ, f j := injective.tsum_eq support
    _ = ∑' m : ℕ, f m := ((Nat.cast_injective (R := ℤ)).tsum_eq naturalSupport).symm
    _ = ∑ m ∈ SieveMass.halfInterval n left, f m := by
      apply tsum_eq_sum
      intro m hm
      have outside : ¬((left : ℤ) < m ∧ m < left + 2 * (halfRadius n : ℤ)) := by
        rintro ⟨lo, hi⟩
        exact hm (Finset.mem_Ioo.mpr ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩)
      simp [f, integerTent_zero hr outside]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro m _
      exact if_congr (in_wheel_class hd hk) (by simp [integerTent, halfTent]) rfl

private theorem six_rough_iff (k : ℕ) : Rough {2, 3} k ↔
    k % 6 ∈ residues 6 {2, 3} := by
  simp only [Rough, residues, mem_filter, mem_range, Nat.mod_lt _ (by decide : 0 < 6), true_and]
  have period (p : ℕ) (hp : p ∈ ({2, 3} : Finset ℕ)) : p ∣ 6 := by
    rcases mem_insert.mp hp with rfl | h
    · decide
    · rw [mem_singleton] at h
      subst p
      decide
  exact forall_congr' (fun p => forall_congr' (fun hp => not_congr (Nat.dvd_mod_iff (period p hp)).symm))

private theorem six_mass {n left d : ℕ} (hn : 2 ≤ n) (hd : 0 < d) :
    HalfBlock.T n left d {2, 3} =
      mass 6 Six.classes ((halfRadius n : ℝ) / d) (((left + halfRadius n : ℕ) : ℝ) / d) /
        ((halfRadius n : ℝ) / d)^2 := by
  classical
  have hr := radius_pos hn
  have dd : 0 < (d : ℝ) := by exact_mod_cast hd
  let a := (halfRadius n : ℝ) / d
  let c := ((left + halfRadius n : ℕ) : ℝ) / d
  have ap : 0 < a := div_pos hr dd
  have phase (j r : ℤ) :
      integerTent n left ((j * 6 + r) * d) = max 0 (a - |(j : ℝ) * 6 + ((r : ℝ) - c)|) / a := by
    have eq : (((j * 6 + r) * d : ℤ) : ℝ) - (left + halfRadius n : ℕ) =
        ((j : ℝ) * 6 + ((r : ℝ) - c)) * d := by
      dsimp [c]
      push_cast
      field_simp
      ring
    rw [integerTent, eq, abs_mul, abs_of_pos dd, ← max_div_div_right ap.le, zero_div]
    congr 1
    dsimp [a]
    field_simp
  have classes : Six.classes = (residues 6 {2, 3}).image (fun r : ℕ => (r : ℤ)) := by decide +kernel
  have split : HalfBlock.raw n left d {2, 3} =
      ∑ k ∈ residues 6 {2, 3}, ∑ m ∈ SieveMass.halfInterval n left,
        if d ∣ m ∧ m / d % 6 = k then halfTent n left m else 0 := by
    rw [sum_comm, HalfBlock.raw]
    apply sum_congr rfl
    intro m _
    by_cases div : d ∣ m
    · simp only [div, true_and, Survives, six_rough_iff]
      simp only [sum_ite_eq]
    · simp [div, Survives]
  rw [HalfBlock.T, split, classes, mass, sum_image (Set.injOn_of_injective Nat.cast_injective)]
  have term (k : ℕ) (hk : k ∈ residues 6 {2, 3}) :
      (∑ m ∈ SieveMass.halfInterval n left,
        if d ∣ m ∧ m / d % 6 = k then halfTent n left m else 0) =
        latticeTent a 6 ((k : ℝ) - c) / a := by
    rw [← wheel_class_sum hr hd (mem_range.mp (mem_filter.mp hk).1), latticeTent, ← tsum_div_const]
    apply tsum_congr
    intro j
    simpa [wheelPoint] using phase j (k : ℤ)
  rw [sum_congr rfl term, ← sum_div]
  dsimp [a, c]
  push_cast
  field_simp

private theorem insert_prime {n left d p : ℕ} {P : Finset ℕ} (hd : 0 < d)
    (hp : p.Prime) (fresh : p ∉ P) (pr : ∀ q ∈ P, q.Prime) :
    HalfBlock.T n left d (insert p P) = HalfBlock.T n left d P - HalfBlock.T n left (d * p) P / p := by
  classical
  have rough : Rough P p := fun q hq h => fresh ((Nat.prime_dvd_prime_iff_eq (pr q hq) hp).mp h ▸ hq)
  have raw : HalfBlock.raw n left d (insert p P) =
      HalfBlock.raw n left d P - HalfBlock.raw n left (d * p) P := by
    unfold HalfBlock.raw
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro m _
    rw [LegendreP2.BlockSieve.survives_mul hd hp.pos pr rough]
    have iff : Survives (insert p P) d m ↔ Survives P d m ∧ ¬ p ∣ m / d := by
      simp only [Survives, Rough, mem_insert]
      constructor
      · rintro ⟨hm, h⟩
        exact ⟨⟨hm, fun q hq => h q (.inr hq)⟩, h p (.inl rfl)⟩
      · rintro ⟨⟨hm, h⟩, hnew⟩
        exact ⟨hm, fun q hq => hq.elim (fun eq => eq.symm ▸ hnew) (h q)⟩
    rw [iff]
    by_cases h : Survives P d m <;> by_cases dv : p ∣ m / d <;> simp [h, dv]
  rw [HalfBlock.T, raw]
  simp only [HalfBlock.T, Nat.cast_mul]
  rw [mul_sub]
  congr 1
  field_simp [show (p : ℝ) ≠ 0 by exact_mod_cast hp.ne_zero]

/-- The signed integer recurrence used to build the second D1 seed. -/
def sixError (upper : Bool) (x : ℕ) :=
  if upper then min (Elementary.up (3 * x ^ 2) Grid.Q) (max (Grid.Q / 2) (3 * x - Grid.Q))
  else min Grid.Q (Elementary.up (4 * x ^ 2) Grid.Q)

def wheelError : List ℕ → Bool → ℕ → ℕ
  | [], upper, x => sixError upper x
  | p :: ps, upper, x =>
    let rounded := Elementary.up (p * wheelError ps upper x + wheelError ps (!upper) (p * x)) (p - 1)
    if upper then rounded else min Grid.Q rounded

private def Accurate (n left : ℕ) (P : Finset ℕ) (fee : Bool → ℕ → ℕ) : Prop :=
  ∀ d x : ℕ, 0 < d → (d : ℝ) / halfRadius n ≤ (x : ℝ) / Grid.Q →
    -((fee false x : ℝ) / Grid.Q) ≤ HalfBlock.T n left d P / V P - 1 ∧
      HalfBlock.T n left d P / V P - 1 ≤ (fee true x : ℝ) / Grid.Q

private theorem coeff_up (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ Elementary.up a b := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr hb)).mpr
  exact_mod_cast (ceilDiv_le_iff_le_mul hb).mp (le_refl (a ⌈/⌉ b)) |>.trans_eq (Nat.mul_comm _ _)

private theorem weighted_nonneg (n left d : ℕ) (P : Finset ℕ) : 0 ≤ HalfBlock.T n left d P := by
  unfold HalfBlock.T HalfBlock.raw
  apply mul_nonneg (by positivity)
  apply sum_nonneg
  intro m _
  split_ifs
  · exact le_max_left ..
  · rfl

private theorem accurate_six {n left : ℕ} (hn : 2 ≤ n) : Accurate n left {2,3} sixError := by
  intro d x hd hx
  let a : ℝ := (halfRadius n : ℝ) / d
  let c : ℝ := ((left + halfRadius n : ℕ) : ℝ) / d
  let m := Greaves.Wheel.mass 6 Greaves.Wheel.Six.classes a c
  have ap : 0 < a := div_pos (radius_pos hn) (Nat.cast_pos.mpr hd)
  have si : 0 < (Grid.Q : ℝ) := by norm_num [Grid.Q]
  have rr := Greaves.Wheel.Six.residual ap.le c
  change -4 ≤ 3 * m - a ^ 2 ∧ 3 * m - a ^ 2 ≤ 3 at rr
  obtain ⟨mn, tiny, large⟩ := Greaves.Wheel.Six.translate_bounds ap.le c
  change (0 : ℝ) ≤ m at mn
  have inva : 1 / a ≤ (x : ℝ) / Grid.Q := by simpa [a, div_eq_mul_inv, mul_comm] using hx
  have sq := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / a) inva 2
  have vh : V ({2, 3} : Finset ℕ) = 1 / 3 := by norm_num [V]
  rw [vh, six_mass hn hd]
  change -((sixError false x : ℝ) / Grid.Q) ≤ m / a ^ 2 / (1 / 3) - 1 ∧
    m / a ^ 2 / (1 / 3) - 1 ≤ (sixError true x : ℝ) / Grid.Q
  have base (k : ℕ) : (k : ℝ) / a ^ 2 ≤ (Elementary.up (k * x ^ 2) Grid.Q : ℝ) / Grid.Q := by
    have up := coeff_up (k * x ^ 2) Grid.Q (by decide)
    push_cast at up
    apply (le_div_iff₀ si).mpr
    calc
      _ = ((k : ℝ) * (1 / a) ^ 2) * Grid.Q := by ring
      _ ≤ ((k : ℝ) * ((x : ℝ) / Grid.Q) ^ 2) * Grid.Q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg _)) si.le
      _ = (k : ℝ) * x ^ 2 / Grid.Q := by field_simp
      _ ≤ _ := up
  have l := base 4
  have u := base 3
  simp only [sixError,Bool.false_eq_true,ite_false,ite_true,Nat.cast_min,←min_div_div_right si.le]
  rw [div_self si.ne']
  constructor
  · have one : -1≤ m/a^2/(1/3)-1 := by linarith only [div_nonneg mn (sq_nonneg a)]
    have four : -4/a^2≤ m/a^2/(1/3)-1 := by
      field_simp; linarith only [rr.1]
    by_cases e : (1:ℝ)≤(Elementary.up (4*x^2) Grid.Q:ℝ)/Grid.Q
    · rw [min_eq_left e];exact one
    · rw [min_eq_right (le_of_not_ge e)]
      exact (neg_le_neg l).trans (by simpa only [Nat.cast_ofNat,neg_div] using four)
  · apply le_min
    · have three : m/a^2/(1/3)-1≤3/a^2 := by field_simp; linarith only [rr.2]
      exact three.trans u
    · rw [Nat.cast_max,←max_div_div_right si.le]
      by_cases small : a≤2
      · refine le_trans ?_ (le_max_right ..)
        have t : m≤a := tiny small
        have y : m/a^2/(1/3)-1≤3/a-1 := by field_simp; nlinarith only [t]
        have z : (3:ℝ)*x-Grid.Q≤(3*x-Grid.Q:ℕ) := by
          by_cases h : Grid.Q≤3*x
          · simp only [Nat.cast_sub h,Nat.cast_mul,Nat.cast_ofNat,le_refl]
          · have e : (3:ℝ)*x≤Grid.Q := by exact_mod_cast (le_of_not_ge h)
            rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero];linarith
        have w := (div_le_div_of_nonneg_right z si.le)
        rw [sub_div,div_self si.ne'] at w
        exact y.trans ((sub_le_sub_right (by
          simpa only [mul_one_div,←mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left inva (by norm_num : (0:ℝ)≤3)) 1).trans w)
      · refine le_trans ?_ (le_max_left ..)
        have e : 2*m≤a^2 := large (le_of_not_ge small)
        have hh : ((Grid.Q/2:ℕ):ℝ)/Grid.Q=1/2 := by norm_num [Grid.Q]
        rw [hh];field_simp;linarith only [e]

private theorem add_prime {n left p : ℕ} {P : Finset ℕ} {f : Bool→ℕ→ℕ}
    (old : Accurate n left P f) (pr : ∀r∈P,r.Prime) (hp : p.Prime) (fresh : p∉P) :
    Accurate n left (insert p P) (fun b x=>
      let r:=Elementary.up (p*f b x+f (!b) (p*x)) (p-1)
      if b then r else min Grid.Q r) := by
  intro d x hd hx
  have px : ((d*p:ℕ):ℝ)/halfRadius n≤((p*x:ℕ):ℝ)/Grid.Q := by
    push_cast; simpa only [mul_div_assoc',mul_comm (d:ℝ)] using mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) p)
  have a:=old d x hd hx
  have b:=old (d*p) (p*x) (Nat.mul_pos hd hp.pos) px
  let E := fun d=>HalfBlock.T n left d P/V P-1
  have pp : 1<(p:ℝ) := by exact_mod_cast hp.one_lt
  have vp:=V_pos pr
  have pos : 0<(p:ℝ)-1 := sub_pos.mpr pp
  have si : 0<(Grid.Q:ℝ) := by norm_num [Grid.Q]
  have eq : HalfBlock.T n left d (insert p P)/V (insert p P)-1=((p:ℝ)*E d-E (d*p))/(p-1) := by
    rw [insert_prime hd hp fresh pr,show V (insert p P)=(1-(p:ℝ)⁻¹)*V P from Finset.prod_insert fresh]
    dsimp [E]
    field_simp [vp.ne',show (p:ℝ)≠0 by positivity,ne_of_gt pp,pos.ne'];ring
  have budget (b : Bool) :
      ((p:ℝ)*((f b x:ℝ)/Grid.Q)+(f (!b) (p*x):ℝ)/Grid.Q)/(p-1)≤(Elementary.up (p*f b x+f (!b) (p*x)) (p-1):ℝ)/Grid.Q := by
    have h:=coeff_up (p*f b x+f (!b) (p*x)) (p-1) (by have := hp.two_le;omega)
    rw [Nat.cast_sub hp.pos,Nat.cast_add,Nat.cast_one,Nat.cast_mul] at h
    calc
      _ = (((p:ℝ)*(f b x)+(f (!b) (p*x):ℝ))/(p-1))/Grid.Q := by ring
      _ ≤ _ := div_le_div_of_nonneg_right h si.le
  have lower : -((Elementary.up (p*f false x+f true (p*x)) (p-1):ℝ)/Grid.Q)≤HalfBlock.T n left d (insert p P)/V (insert p P)-1 := by
    have h := budget false
    rw [eq]
    have s : -(((p:ℝ)*((f false x:ℝ)/Grid.Q)+(f true (p*x):ℝ)/Grid.Q)/(p-1))≤((p:ℝ)*E d-E (d*p))/(p-1) := by
      rw [←neg_div]
      apply div_le_div_of_nonneg_right _ pos.le
      dsimp [E]
      linarith only [mul_le_mul_of_nonneg_left a.1 (by positivity : 0≤(p:ℝ)),b.2]
    exact (neg_le_neg h).trans s
  have l0 := div_nonneg (weighted_nonneg n left d (insert p P)) (V_pos (B:=insert p P) (fun q h=>by
    rcases mem_insert.mp h with rfl|mem;exact hp;exact pr _ mem)).le
  simp only [Bool.false_eq_true,ite_false,ite_true,Bool.not_false,Bool.not_true,Nat.cast_min,←min_div_div_right si.le,div_self si.ne']
  constructor
  · by_cases e : (1:ℝ)≤(Elementary.up (p*f false x+f true (p*x)) (p-1):ℝ)/Grid.Q
    · rw [min_eq_left e];linarith only [l0]
    · rw [min_eq_right (le_of_not_ge e)];exact lower
  · rw [eq]
    apply le_trans _ (budget true)
    apply div_le_div_of_nonneg_right _ pos.le
    simp only [Bool.not_true] at *
    dsimp [E]
    linarith only [mul_le_mul_of_nonneg_left a.2 (le_trans (by norm_num) pp.le),b.1]

private theorem wheel_accurate {n left : ℕ} (hn : 2 ≤ n) :
    Accurate n left (Nat.primesBelow 12) (wheelError [11, 7, 5]) := by
  have six := accurate_six (left := left) hn
  have five := add_prime (p := 5) six (by decide +kernel) (by decide) (by decide)
  have seven := add_prime (p := 7) five (by decide +kernel) (by decide) (by decide)
  have eleven := add_prime (p := 11) seven (by decide +kernel) (by decide) (by decide)
  rw [show Nat.primesBelow 12 = insert 11 (insert 7 (insert 5 {2, 3})) by decide]
  exact eleven

/-- The period-six route, with 5, 7, and 11 added in that order. -/
def shortcutError (upper : Bool) (master address : ℕ) : ℕ :=
  wheelError [11, 7, 5] upper (halfWheelWord master address)

/-- The exact minimum used at initialization by `cofactors.cpp`. -/
def seedError (upper : Bool) (master address : ℕ) : ℕ :=
  min (halfWheelError upper master address) (shortcutError upper master address)

theorem shortcut_actual {n left d a master address : ℕ}
    (hn : 2 ^ 48 ≤ n) (hd : 0 < d) (hm : a ≤ master)
    (height : 2 ^ a ≤ ((n + 1) ^ 2 - 1) ^ 4) (addressLimit : address ≤ 2 * master + 48)
    (encoded : d ^ 16 * 2 ^ (2 * (master - a) + 16) ≤ 2 ^ address) :
    let normalized := HalfBlock.T n left d (Nat.primesBelow 12) / V (Nat.primesBelow 12) - 1;
    -((shortcutError false master address : ℝ) / Grid.Q) ≤ normalized ∧
      normalized ≤ (shortcutError true master address : ℝ) / Grid.Q := by
  have nTwo : 2 ≤ n := (by decide : 2 ≤ (2 : ℕ) ^ 48).trans hn
  have radius := halfWheelAddress hn hm height addressLimit encoded
  have word := halfWheelWord_bound master address
  have scale : (0 : ℝ) < 2 ^ 43 := by positivity
  have ratio : halfWheelGrid master address + 1 / (2 : ℝ) ^ 43 ≤
      (halfWheelWord master address : ℝ) / Grid.Q := by
    rw [show (Grid.Q : ℝ) = (2 : ℝ) ^ 43 by norm_num [Grid.Q], le_div_iff₀ scale]
    calc
      _ = (2 : ℝ) ^ 43 * halfWheelGrid master address + 1 := by field_simp
      _ ≤ _ := word
  exact wheel_accurate nTwo d (halfWheelWord master address) hd (radius.trans ratio)

theorem seed_actual {n left d a master address : ℕ}
    (hn : 2 ^ 48 ≤ n) (hd : 0 < d) (hm : a ≤ master)
    (height : 2 ^ a ≤ ((n + 1) ^ 2 - 1) ^ 4) (addressLimit : address ≤ 2 * master + 48)
    (encoded : d ^ 16 * 2 ^ (2 * (master - a) + 16) ≤ 2 ^ address) :
    let normalized := HalfBlock.T n left d (Nat.primesBelow 12) / V (Nat.primesBelow 12) - 1;
    -((seedError false master address : ℝ) / Grid.Q) ≤ normalized ∧
      normalized ≤ (seedError true master address : ℝ) / Grid.Q := by
  have full := halfWheelSeed_actual (left := left) hn hd hm height addressLimit encoded
  have short := shortcut_actual (left := left) hn hd hm height addressLimit encoded
  have normalize : HalfBlock.T n left d (Nat.primesBelow 12) =
      SieveMass.normalizedCofactorMass n left d 12 := by
    unfold HalfBlock.T SieveMass.normalizedCofactorMass
    rw [← HalfBlock.raw_primesBelow]
    norm_num
  have density : V (Nat.primesBelow 12) = 480 / 2310 := by
    rw [show Nat.primesBelow 12 = {2, 3, 5, 7, 11} by decide, V]
    norm_num [prod_insert]
  have scale : (0 : ℝ) ≤ Grid.Q := by positivity
  have gridScale : (Grid.Q : ℝ) = (2 : ℝ) ^ 43 := by norm_num [Grid.Q]
  dsimp only [seedError]
  simp only [Nat.cast_min, ← min_div_div_right scale, ← max_neg_neg]
  dsimp only at full short
  rw [← normalize, ← density, ← gridScale] at full
  exact ⟨max_le (by simpa only [neg_div] using full.1) short.1, le_min full.2 short.2⟩

#print axioms seed_actual

end OppermannP2.HalfWheelShortcut
