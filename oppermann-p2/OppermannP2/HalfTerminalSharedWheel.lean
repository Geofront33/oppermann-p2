import OppermannP2.HalfTerminalQuadraticWheel

/-! Adding a prime to a period wheel preserves an exact signed relation
between the two triangle scales. -/

namespace OppermannP2.HalfTerminalSharedWheel

open Finset LegendreP2
open Greaves.Wheel (mass)

noncomputable section

def classes (W : ℕ) : Finset ℤ :=
  (Ico 0 (W:ℤ)).filter fun j => j.gcd (W:ℤ) = 1

theorem classes_range {W : ℕ} {r : ℤ} (hr : r ∈ classes W) :
    0 ≤ r ∧ r < (W:ℤ) :=
  mem_Ico.mp (mem_filter.mp hr).1

def hat (a c : ℝ) (k : ℤ) : ℝ := max 0 (a-|(k:ℝ)-c|)

private def window (a c : ℝ) : Finset ℤ := Icc ⌊c-a⌋ ⌈c+a⌉

private theorem hat_zero {a c : ℝ} {k : ℤ} (outside : k ∉ window a c) :
    hat a c k = 0 := by
  have sign : ¬ (⌊c-a⌋ ≤ k ∧ k ≤ ⌈c+a⌉) := by
    simpa only [window,mem_Icc] using outside
  apply max_eq_left
  by_cases left : ⌊c-a⌋ ≤ k
  · have above : ⌈c+a⌉ ≤ k := le_of_lt (lt_of_not_ge fun h => sign ⟨left,h⟩)
    have real : (c+a) ≤ (k:ℝ) := (Int.le_ceil _).trans (by exact_mod_cast above)
    linarith only [real,le_abs_self ((k:ℝ)-c)]
  · have below : k ≤ ⌊c-a⌋ := le_of_lt (lt_of_not_ge left)
    have real : (k:ℝ) ≤ c-a := (by exact_mod_cast below : (k:ℝ) ≤ (⌊c-a⌋:ℤ)).trans
      (Int.floor_le _)
    linarith only [real,neg_le_abs ((k:ℝ)-c)]

private theorem mask_summable (P : ℤ → Prop) [DecidablePred P] (a c : ℝ) :
    Summable (fun k : ℤ => if P k then hat a c k else 0) := by
  apply summable_of_ne_finset_zero (s:=window a c)
  intro k outside
  simp only [hat_zero outside,ite_self]

private theorem split_classes {W : ℕ} (positive : 0 < W) (R : Finset ℤ)
    (ranges : ∀ r ∈ R, 0 ≤ r ∧ r < (W:ℤ)) (a c : ℝ) :
    mass W R a c = ∑' k : ℤ, if k % (W:ℤ) ∈ R then hat a c k else 0 := by
  classical
  have wz : (0:ℤ)<W := by exact_mod_cast positive
  let part (r k : ℤ) := if k % (W:ℤ) = r then hat a c k else 0
  have classSum (r : ℤ) (hr : r ∈ R) :
      latticeTent a W ((r:ℝ)-c) = ∑' k : ℤ, part r k := by
    let atClass (j : ℤ) := r+j*(W:ℤ)
    have rem (j : ℤ) : atClass j % (W:ℤ)=r := by
      change (r+j*(W:ℤ)) % (W:ℤ)=r
      rw [Int.add_mul_emod_self_right,Int.emod_eq_of_lt (ranges r hr).1 (ranges r hr).2]
    have injective : Function.Injective atClass := by
      intro i j equal
      exact mul_right_cancel₀ wz.ne' (add_left_cancel equal)
    have support : Function.support (part r) ⊆ Set.range atClass := by
      intro k hk
      have equal : k%(W:ℤ)=r := by
        by_contra wrong
        exact hk (ite_eq_right wrong)
      refine ⟨k/(W:ℤ),?_⟩
      change r+k/(W:ℤ)*(W:ℤ)=k
      rw [←equal,mul_comm (k/(W:ℤ)) (W:ℤ)]
      exact Int.emod_add_mul_ediv k W
    calc
      _ = ∑' j : ℤ, part r (atClass j) := by
        unfold latticeTent
        apply tsum_congr
        intro j
        rw [show part r (atClass j) = hat a c (atClass j) from ite_eq_left (rem j)]
        unfold hat atClass
        push_cast
        congr 3
        ring
      _ = _ := injective.tsum_eq support
  unfold mass
  rw [sum_congr rfl classSum]
  have restrict (r : ℤ) :
      (∑' k : ℤ, part r k) = ∑ k ∈ window a c, part r k := by
    apply tsum_eq_sum
    intro k outside
    simp only [part,hat_zero outside,ite_self]
  simp_rw [restrict]
  rw [sum_comm]
  trans ∑ k ∈ window a c, if k % (W:ℤ) ∈ R then hat a c k else 0
  · apply sum_congr rfl
    intro k _
    simp only [part,eq_comm,Finset.sum_ite_eq']
  · symm
    apply tsum_eq_sum
    intro k outside
    simp only [hat_zero outside,ite_self]

/-- The same wheel mass as the residue-class form, with divisibility on the
original lattice. -/
theorem mass_eq_tsum {W : ℕ} (positive : 0 < W) (a c : ℝ) :
    mass W (classes W) a c = ∑' k : ℤ, if k.natAbs.Coprime W then hat a c k else 0 := by
  rw [split_classes positive _ (fun _ => classes_range)]
  have wz : (0:ℤ)<W := by exact_mod_cast positive
  apply tsum_congr
  intro k
  have cop : k % (W:ℤ) ∈ classes W ↔ k.natAbs.Coprime W := by
    have range : k%(W:ℤ) ∈ Finset.Ico 0 (W:ℤ) :=
      mem_Ico.mpr ⟨Int.emod_nonneg _ wz.ne',Int.emod_lt_of_pos _ wz⟩
    have gcd : (k%(W:ℤ)).gcd (W:ℤ)=k.natAbs.gcd W := by
      rw [Int.gcd_emod,Int.gcd_def,Int.natAbs_natCast]
    change k%(W:ℤ) ∈ Finset.filter (fun j : ℤ => j.gcd W=1) (Finset.Ico 0 (W:ℤ)) ↔ _
    exact ⟨fun h => gcd.symm.trans (mem_filter.mp h).2,
      fun h => mem_filter.mpr ⟨range,gcd.trans h⟩⟩
  rw [if_congr cop rfl rfl]

private theorem coprime_iff_prime_nondvd {q : ℕ} (pq : q.Prime) (k : ℤ) :
    k.natAbs.Coprime q ↔ ¬((q:ℤ)∣k) := by
  rw [Nat.coprime_comm,pq.coprime_iff_not_dvd,←Int.natCast_dvd_natCast,Int.dvd_natAbs]

/-- Exact joint-phase relation for the enlarged wheel, with no assumption on
the center or radius. -/
theorem add_prime {W q : ℕ} (positive : 0 < W) (prime : q.Prime) (cop : q.Coprime W)
    (a c : ℝ) :
    mass (W*q) (classes (W*q)) a c =
      mass W (classes W) a c-(q:ℝ)*mass W (classes W) (a/q) (c/q) := by
  classical
  have qp : (0:ℝ)<q := by exact_mod_cast prime.pos
  have qz : (0:ℤ)<q := by exact_mod_cast prime.pos
  let kept k := if k.natAbs.Coprime W then hat a c k else 0
  let removed k := if k.natAbs.Coprime W ∧ (q:ℤ)∣k then hat a c k else 0
  rw [mass_eq_tsum (Nat.mul_pos positive prime.pos),mass_eq_tsum positive,mass_eq_tsum positive]
  have reduce (k : ℤ) :
      (if k.natAbs.Coprime (W*q) then hat a c k else 0)=kept k-removed k := by
    simp only [Nat.coprime_mul_iff_right,coprime_iff_prime_nondvd prime]
    by_cases base : k.natAbs.Coprime W <;> by_cases dv : (q:ℤ)∣k <;> simp [kept,removed,base,dv]
  rw [tsum_congr reduce,
    (mask_summable (fun k => k.natAbs.Coprime W) ..).tsum_sub
      (mask_summable (fun k => k.natAbs.Coprime W ∧ (q:ℤ)∣k) ..)]
  congr 1
  let multiple (k : ℤ) := (q:ℤ)*k
  have injective : Function.Injective multiple := by
    intro i j equal
    exact mul_left_cancel₀ qz.ne' equal
  have support : Function.support removed ⊆ Set.range multiple := by
    intro k hk
    by_cases dv : (q:ℤ)∣k
    · obtain ⟨j,eq⟩ := dv
      exact ⟨j,eq.symm⟩
    · exact False.elim (hk (by simp [removed,dv]))
  rw [←injective.tsum_eq support,←tsum_mul_left]
  apply tsum_congr
  intro k
  have preserve : (multiple k).natAbs.Coprime W ↔ k.natAbs.Coprime W := by
    dsimp only [multiple]
    rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.coprime_mul_iff_left]
    exact and_iff_right cop
  have dvd : (q:ℤ) ∣ multiple k := dvd_mul_right ..
  simp only [removed,preserve,dvd,and_true]
  split
  · unfold hat multiple
    push_cast
    have gap : (q:ℝ)*(k:ℝ)-c = (q:ℝ)*((k:ℝ)-c/q) := by field_simp
    rw [gap,abs_mul,abs_of_pos qp, mul_max_of_nonneg _ _ qp.le,mul_zero]
    congr 1
    field_simp
  · simp

/-- Center reflection permits the corner checker to scan half a period. -/
theorem reflect {W : ℕ} (positive : 0 < W) (a c : ℝ) :
    mass W (classes W) a (-c) = mass W (classes W) a c := by
  rw [mass_eq_tsum positive,mass_eq_tsum positive]
  let f (k : ℤ) := if k.natAbs.Coprime W then hat a c k else 0
  trans ∑' k : ℤ, f ((Equiv.neg ℤ) k)
  · apply tsum_congr
    intro k
    simp only [f,Equiv.neg_apply,Int.natAbs_neg,hat,Int.cast_neg,sub_neg_eq_add]
    rw [show (-(k:ℝ))-c= -((k:ℝ)+c) by ring,abs_neg]
  · exact (Equiv.neg ℤ).tsum_eq f

theorem classes_of_prime_product (P : Finset ℕ)
    (prime : ∀ q ∈ P, q.Prime) {W : ℕ} (assemble : ∏ q ∈ P, q = W) :
    (Greaves.Wheel.residues W P).image (fun j : ℕ => (j:ℤ)) = classes W := by
  ext k
  have criterion (m : ℕ) : (∀ q ∈ P, ¬q∣m) ↔ m.Coprime W := by
    rw [←assemble,Nat.coprime_prod_right_iff]
    exact forall₂_congr fun q hq => (Nat.coprime_comm.trans (prime q hq).coprime_iff_not_dvd).symm
  constructor
  · intro h
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    have spec := mem_filter.mp hm
    apply mem_filter.mpr
    exact ⟨mem_Ico.mpr ⟨Int.natCast_nonneg _,by exact_mod_cast mem_range.mp spec.1⟩,
      by simpa only [Int.gcd_natCast_natCast] using (criterion m).mp spec.2⟩
  · intro h
    have hz := classes_range h
    lift k to ℕ using hz.1
    refine mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_range.mpr (by exact_mod_cast hz.2),?_⟩,rfl⟩
    apply (criterion k).mpr
    exact (Int.gcd_natCast_natCast k W).symm.trans (mem_filter.mp h).2

private theorem classes2310 : Greaves.Wheel.Full.classes = classes 2310 := by
  exact classes_of_prime_product Greaves.Wheel.Full.primes
    (by intro q hq; fin_cases hq <;> decide) (by decide)

/-- A verified bound on the small wheel controls the far side of an enlarged
wheel without enumerating any further radii. -/
theorem enlarge_residual {W q : ℕ} (positive : 0 < W) (prime : q.Prime) (cop : q.Coprime W)
    (density C : ℝ) (bounded : ∀ {a : ℝ}, 0≤a → ∀ c : ℝ,
      |mass W (classes W) a c-density*a^2|≤C) {a : ℝ} (a0 : 0≤a) (c : ℝ) :
    |mass (W*q) (classes (W*q)) a c-density*(1-1/(q:ℝ))*a^2| ≤ (q+1)*C := by
  have qp : (0:ℝ)<q := by exact_mod_cast prime.pos
  have shift (t : ℝ) : density*t^2-(q:ℝ)*(density*(t/q)^2)=density*(1-1/(q:ℝ))*t^2 := by
    field_simp
  have lhs :
      mass (W*q) (classes (W*q)) a c-density*(1-1/(q:ℝ))*a^2 =
        (mass W (classes W) a c-density*a^2) -
          (q:ℝ)*(mass W (classes W) (a/q) (c/q)-density*(a/q)^2) := by
    rw [add_prime positive prime cop,←shift]
    ring
  rw [lhs]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos qp]
  have main := add_le_add (bounded a0 c) (mul_le_mul_of_nonneg_left
    (bounded (div_nonneg a0 qp.le) (c/q)) qp.le)
  linarith only [main]

private theorem residual2310 {a : ℝ} (a0 : 0≤a) (c : ℝ) :
    |mass 2310 (classes 2310) a c-(16/77:ℝ)*a^2| ≤ 529 := by
  obtain ⟨low,high⟩ := Greaves.Wheel.Full.residual a0 c
  rw [classes2310] at low high
  norm_num at low high
  apply abs_le.mpr
  constructor <;> linarith only [low,high]

theorem residual30030 {a : ℝ} (a0 : 0≤a) (c : ℝ) :
    |mass 30030 (classes 30030) a c-(192/1001:ℝ)*a^2| ≤ 7406 := by
  have large := enlarge_residual (W:=2310) (q:=13) (by decide) (by decide) (by decide)
    (16/77) 529 residual2310 a0 c
  convert large using 1 <;> norm_num

theorem residual510510 {a : ℝ} (a0 : 0≤a) (c : ℝ) :
    |mass 510510 (classes 510510) a c-(3072/17017:ℝ)*a^2| ≤ 133308 := by
  have large := enlarge_residual (W:=30030) (q:=17) (by decide) (by decide) (by decide)
    (192/1001) 7406 residual30030 a0 c
  convert large using 1 <;> norm_num


/-- After reflection, half-period corner bounds suffice. The radius limit is
independent of the period, so one can use the analytic residual past it. -/
theorem phase_of_clipped_corners {W limit : ℕ} (wp : 0<W) (radiusFits : limit≤2*W)
    (low high : ℕ → ℤ)
    (checked : ∀ v ≤ limit, ∀ i ≤ W,
      low v ≤ Greaves.Wheel.cornersAt (Greaves.Wheel.tile W (classes W)) i v ∧
        Greaves.Wheel.cornersAt (Greaves.Wheel.tile W (classes W)) i v ≤ high v)
    {a : ℝ} (a0 : 0≤a) (room : ⌊2*a⌋₊+1≤limit) (c : ℝ) :
    let j := ⌊2*a⌋₊
    let t := 2*a-j
    (1-t)*(low j:ℝ)+t*(low (j+1):ℝ)≤2*mass W (classes W) a c ∧
      2*mass W (classes W) a c≤(1-t)*(high j:ℝ)+t*(high (j+1):ℝ) := by
  classical
  let R := classes W
  let tile := Greaves.Wheel.tile W R
  have width : (0:ℝ)<W := by exact_mod_cast wp
  have jpos : (0:ℝ)≤2*a := by linarith
  let j := ⌊2*a⌋₊
  let t := 2*a-j
  have t0 : 0≤t := sub_nonneg.mpr (Nat.floor_le jpos)
  have t1 : t≤1 := by
    have bound := Nat.lt_floor_add_one (2*a)
    dsimp [t,j]
    linarith
  have aW : a≤W := by
    have bound := Nat.lt_floor_add_one (2*a)
    have cast : (j:ℝ)+1≤2*(W:ℝ) := by
      exact_mod_cast (room.trans radiusFits : j+1≤2*W)
    linarith only [bound,cast]
  obtain ⟨y,y0,yW,eq⟩ := Greaves.Wheel.reduce_center wp c
  have reduce : ∃ z : ℝ, 0≤z ∧ 2*z≤W ∧ mass W R a c=mass W R a z := by
    by_cases half : 2*y≤W
    · exact ⟨y,y0,half,eq R a⟩
    refine ⟨W-y,by linarith,by linarith,?_⟩
    rw [eq R a]
    have shifted := Greaves.Wheel.center_period W R a (-y) (1:ℤ)
    rw [show mass W R a y=mass W R a (-y) from (reflect wp a y).symm]
    simpa only [Int.cast_one,one_mul,neg_add_eq_sub] using shifted.symm
  obtain ⟨z,z0,zW,eqMass⟩ := reduce
  let i := ⌊2*z⌋₊
  let f := 2*z-i
  have f0 : 0≤f := sub_nonneg.mpr (Nat.floor_le (by positivity))
  have f1 : f≤1 := by
    have bound := Nat.lt_floor_add_one (2*z)
    dsimp [f,i]
    linarith
  have iBound : i≤W := Nat.floor_le_of_le zW
  have rawEq {k u : ℕ} (kFits : k≤limit) (uFits : u≤W+1) :
      Greaves.Wheel.raw tile u k = 2*mass W R ((k:ℝ)/2) ((u:ℝ)/2) := by
    have kBound : (k:ℝ)≤2*(W:ℝ) := by exact_mod_cast kFits.trans radiusFits
    have uBound : (u:ℝ)≤(W:ℝ)+1 := by exact_mod_cast uFits
    have wOne : (1:ℝ)≤W := by exact_mod_cast wp
    have h := Greaves.Wheel.tile_raw wp R (fun _ => classes_range) (a:=(k:ℝ)/2) (c:=(u:ℝ)/2)
      (by linarith) (by positivity) (by linarith)
    simp only [show (2:ℝ)*((u:ℝ)/2)=u by ring,show (2:ℝ)*((k:ℝ)/2)=k by ring] at h
    exact h
  have node (k u : ℕ) (kFits : k≤limit) (uFits : u≤W+1) :
      (low k:ℝ)≤Greaves.Wheel.raw tile u k ∧ Greaves.Wheel.raw tile u k≤(high k:ℝ) := by
    have baseNode {u : ℕ} (h : u≤W) :
        (low k:ℝ)≤Greaves.Wheel.raw tile u k ∧ Greaves.Wheel.raw tile u k≤(high k:ℝ) := by
      rw [←Greaves.Wheel.cornersAt_eq]
      exact_mod_cast checked k kFits u h
    by_cases direct : u≤W
    · exact baseNode direct
    have idx : u=W+1 := by omega
    have reflected : (W:ℝ)-(u:ℝ)/2 = ((W-1:ℕ):ℝ)/2 := by
      rw [Nat.cast_sub wp,idx]
      push_cast
      ring
    have same : mass W R ((k:ℝ)/2) ((u:ℝ)/2) =
        mass W R ((k:ℝ)/2) (((W-1:ℕ):ℝ)/2) := by
      rw [←reflected]
      have shifted := Greaves.Wheel.center_period W R ((k:ℝ)/2) (-((u:ℝ)/2)) (1:ℤ)
      rw [show mass W R ((k:ℝ)/2) ((u:ℝ)/2)=mass W R ((k:ℝ)/2) (-((u:ℝ)/2)) from
        (reflect wp ((k:ℝ)/2) ((u:ℝ)/2)).symm]
      simpa only [Int.cast_one,one_mul,neg_add_eq_sub] using shifted.symm
    rw [rawEq kFits uFits,same,←rawEq kFits (by omega : W-1≤W+1)]
    exact baseNode (by omega)
  have rawBounds := Greaves.Wheel.raw_bounds tile (i:ℤ) (j:ℤ) (f:=f) (t:=t)
    f0 f1 t0 t1 (l₀:=low j) (l₁:=low (j+1)) (h₀:=high j) (h₁:=high (j+1))
  push_cast at rawBounds
  have row (k : ℕ) (kFits : k≤limit) (v : ℝ) (hv : v=(i:ℝ) ∨ v=(i:ℝ)+1) :
      (low k:ℝ)≤Greaves.Wheel.raw tile v k ∧ Greaves.Wheel.raw tile v k≤(high k:ℝ) := by
    rcases hv with rfl|rfl
    · exact node k i kFits (by omega)
    · simpa using node k (i+1) kFits (by omega)
  have result := rawBounds (row j (by omega)) (by simpa using row (j+1) room)
  change _≤2*mass W R a c ∧ 2*mass W R a c≤_
  rw [eqMass,←Greaves.Wheel.tile_raw wp R (fun _ => classes_range) aW z0 (by linarith)]
  convert result using 3 <;> dsimp [f,t] <;> ring


#print axioms phase_of_clipped_corners
#print axioms add_prime
#print axioms reflect
#print axioms residual30030
#print axioms residual510510

end

end OppermannP2.HalfTerminalSharedWheel

