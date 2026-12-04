module

public import LegendreP2.NestedReadout

@[expose] public section

namespace LegendreP2.NestedGeometry

noncomputable section
open scoped BigOperators Classical

/-- Routed ordinary factors and an optional prime mark. This has no hidden
data beyond the pair consisting of the mark and ordinary modulus. -/
structure Routed (A : ℝ) (marked : Bool) where
  xs : List ℕ
  p : ℕ
  ord : xs.Pairwise (· > ·)
  primes : ∀ q ∈ xs, q.Prime
  mark : if marked then p.Prime ∧ ∀ q ∈ xs, q<p else p=1
  pieces : Pieces xs
  route : Route A pieces

def Routed.coords {A : ℝ} {b : Bool} (z : Routed A b) : ℕ×ℕ :=
  (z.pieces.row,z.p*z.pieces.mid.prod)

def readPair (marked : Bool) (i : ℕ×ℕ) : ℕ×ℕ :=
  let p := if marked then (factors i.2).headD 1 else 1
  (p,(i.1*i.2)/p)

theorem Routed.modulus {A : ℝ} {b : Bool} (z : Routed A b) :
    z.coords.1*z.coords.2=z.p*z.xs.prod := by
  unfold Routed.coords
  simp only
  rw [← z.pieces.product]
  ring

theorem Routed.readPair_coords {A : ℝ} {b : Bool} (z : Routed A b) :
    readPair b z.coords=(z.p,z.xs.prod) := by
  have hp : (if b then (factors z.coords.2).headD 1 else 1) = z.p := by
    cases b with
    | false => simpa only [Bool.false_eq_true,if_false] using z.mark.symm
    | true =>
      obtain ⟨hp,ht⟩ := z.mark
      have h := read_marked z.pieces z.ord z.primes hp ht
      simp [Routed.coords,h]
  have hp0 : 0 < z.p := by
    cases b with
    | false => have h : z.p=1 := z.mark; omega
    | true => exact z.mark.1.pos
  simp only [readPair,hp,z.modulus,Nat.mul_div_cancel_left _ hp0]

theorem Routed.ext_modulus {A : ℝ} {b : Bool} {x y : Routed A b} (pp : x.p=y.p)
    (dd : x.xs.prod=y.xs.prod) : x=y := by
  have xx : x.xs=y.xs := (factors_prod x.ord x.primes).symm.trans
    ((congrArg factors dd).trans (factors_prod y.ord y.primes))
  cases x with
  | mk xs p xo xp xm xv xt =>
    cases y with
    | mk ys q yo yp ym yv yt =>
      dsimp at pp xx
      subst ys q
      have hh := xt.unique yt (fun z hz => (xp z hz).one_le)
      subst yv
      rfl

theorem coords_injective {A : ℝ} {b : Bool} : Function.Injective (@Routed.coords A b) := by
  intro x y he
  have eq := (x.readPair_coords).symm.trans ((congrArg (readPair b) he).trans y.readPair_coords)
  exact Routed.ext_modulus (Prod.mk.inj eq).1 (Prod.mk.inj eq).2

/-- A finite table of actual marked or unmarked divisor terms may be pushed
onto dyadic row/column coordinates without duplicating any source term.
The coefficient can depend arbitrarily on the original mark and modulus. -/
theorem reindex {A : ℝ} {b : Bool} (I : Finset (Routed A b)) (W : ℕ → ℕ → ℂ)
    (g : ℕ → ℂ) :
    (∑ z ∈ I, W z.p z.xs.prod * g (z.p*z.xs.prod)) =
      ∑ i ∈ I.image Routed.coords, W (readPair b i).1 (readPair b i).2 * g (i.1*i.2) := by
  rw [Finset.sum_image (fun a _ b _ h => coords_injective h)]
  apply Finset.sum_congr rfl
  intro z _
  rw [z.readPair_coords,z.modulus]

/-- A source indexed directly by (mark, divisor), before recording the
geometry, is injectable into the same row/column coordinates. -/
theorem reindex_pairs {A : ℝ} {b : Bool} (I : Finset (ℕ×ℕ)) (z : (ℕ×ℕ) → Routed A b)
    (hz : ∀ i ∈ I, ((z i).p,(z i).xs.prod)=i) (W : ℕ → ℕ → ℂ) (g : ℕ → ℂ) :
    (∑ i ∈ I, W i.1 i.2 * g (i.1*i.2)) =
      ∑ j ∈ I.image (fun i => (z i).coords), W (readPair b j).1 (readPair b j).2 * g (j.1*j.2) := by
  have hinj : Set.InjOn (fun i => (z i).coords) (I : Set (ℕ×ℕ)) := by
    intro i hi j hj eq
    have e := ((z i).readPair_coords).symm.trans ((congrArg (readPair b) eq).trans (z j).readPair_coords)
    exact (hz i hi).symm.trans (e.trans (hz j hj))
  rw [Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro i hi
  have h₁ : (z i).p=i.1 := congrArg Prod.fst (hz i hi)
  have h₂ : (z i).xs.prod=i.2 := congrArg Prod.snd (hz i hi)
  rw [(z i).readPair_coords,(z i).modulus]
  simp only [h₁,h₂]

def Routed.number {A : ℝ} {b : Bool} (z : Routed A b) := z.p*z.xs.prod

theorem Routed.number_pos {A : ℝ} {b : Bool} (z : Routed A b) : 0<z.number := by
  have hd := prod_pos (fun q h => (z.primes q h).one_le)
  apply Nat.mul_pos _ hd
  cases b with
  | true => exact z.mark.1.pos
  | false => have h : z.p=1 := z.mark; omega

theorem Routed.decode_number {A : ℝ} {b : Bool} (z : Routed A b) :
    readPair b (1,z.number) = (z.p,z.xs.prod) := by
  cases b with
  | false =>
    have hm : z.p=1 := z.mark
    simp [readPair,Routed.number,hm]
  | true =>
    obtain ⟨hp,ht⟩ := z.mark
    have o : (z.p::z.xs).Pairwise (· > ·) := List.pairwise_cons.mpr ⟨ht,z.ord⟩
    have ff := factors_prod o (fun q h => by rcases List.mem_cons.mp h with rfl | h; exact hp; exact z.primes q h)
    change factors (z.p*z.xs.prod)=z.p::z.xs at ff
    simp only [readPair,if_true,ff,List.headD_cons,one_mul,Routed.number,Nat.mul_div_cancel_left _ hp.pos]

theorem number_injective {A : ℝ} {b : Bool} : Function.Injective (@Routed.number A b) := by
  intro x y he
  have eq := x.decode_number.symm.trans ((congrArg (fun n => readPair b (1,n)) he).trans y.decode_number)
  exact Routed.ext_modulus (Prod.mk.inj eq).1 (Prod.mk.inj eq).2

/-- Direct treatment of all small rectangles together for one sieve weight.
Every original squarefree modulus is counted once, including the marked case
because its sole large prime is recoverable from the total modulus. -/
theorem low_floor_sum {A : ℝ} {b : Bool} (I : Finset (Routed A b)) (W : Routed A b → ℂ)
    (u v e B : ℝ) (hB : 0≤B) (hW : ∀ z ∈ I, ‖W z‖ ≤ 1)
    (box : ∀ z ∈ I, ∃ M L : ℕ, z.coords.1<2*M ∧ z.coords.2<2*L ∧ (M:ℝ)*L≤B) :
    ‖∑ z ∈ I, W z * (Bilinear.remainder u v (e*z.number):ℂ)‖ ≤ 4*B := by
  have hcard : I.card ≤ ⌊4*B⌋₊ := by
    have hsub : I.image Routed.number ⊆ Finset.Icc 1 ⌊4*B⌋₊ := by
      intro n hn
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨M,L,hm,hl,hD⟩ := box z hz
      refine Finset.mem_Icc.mpr ⟨z.number_pos,Nat.le_floor ?_⟩
      have hm' : (z.coords.1:ℝ) ≤ 2*M := by exact_mod_cast hm.le
      have hl' : (z.coords.2:ℝ) ≤ 2*L := by exact_mod_cast hl.le
      have hd : (z.number:ℝ)=z.coords.1*(z.coords.2:ℝ) := by exact_mod_cast z.modulus.symm
      rw [hd]
      nlinarith only [hD,mul_le_mul hm' hl' (Nat.cast_nonneg _) (by positivity)]
    have hc := Finset.card_le_card hsub
    simpa [Finset.card_image_of_injective _ number_injective] using hc
  calc
    _ ≤ ∑ z ∈ I, ‖W z * (Bilinear.remainder u v (e*z.number):ℂ)‖ := norm_sum_le ..
    _ ≤ ∑ _z ∈ I, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro z hz
      rw [norm_mul, Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_one₀ (hW z hz) (abs_nonneg _) (Bilinear.abs_remainder_lt_one ..).le
    _ = I.card := by simp
    _ ≤ (⌊4*B⌋₊:ℝ) := by exact_mod_cast hcard
    _ ≤ _ := Nat.floor_le (by positivity)

/-- Powers of two used to index the two dyadic axes. -/
def axis (X coefficient : ℝ) := Finset.range ⌊coefficient*Real.log X⌋₊

private theorem inside_axis {m : ℕ} {X δ coefficient : ℝ} (hm : 0<m) (hX : 1<X)
    (hlog : 8900 ≤ Real.log X) (hsize : (m:ℝ) ≤ X^δ)
    (hroom : δ+1/8900 ≤ 0.693*coefficient) :
    m.log2 ∈ axis X coefficient := by
  have h₂ := Nat.log2_self_le hm.ne'
  have hl : (2:ℝ)^m.log2 ≤ m := by exact_mod_cast h₂
  have hl' := Real.log_le_log (by positivity) hl
  rw [Real.log_pow] at hl'
  have hx := zero_lt_one.trans hX
  have hmp : (0:ℝ)<m := by exact_mod_cast hm
  have hu := Real.log_le_log hmp hsize
  rw [Real.log_rpow hx] at hu
  have lb : 0.693 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  apply Finset.mem_range.mpr
  apply Nat.le_floor
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left lb (Nat.cast_nonneg m.log2),hl',hu,
    mul_le_mul_of_nonneg_right hroom (show 0 ≤ Real.log X by linarith),hlog]

/-- All nonempty boxes of the nested sieve lie among the actual claimed
numbers of dyadic intervals on the two axes. -/
theorem dyadic_axes {M L : ℕ} {X : ℝ} (hM : 0<M) (hL : 0<L) (hX : 1<X)
    (hlog : 8900 ≤ Real.log X) (mcap : (M:ℝ) ≤ X^(alpha+u)) (lcap : (L:ℝ) ≤ X^vmax) :
    M.log2 ∈ axis X 0.38 ∧ L.log2 ∈ axis X 0.70 ∧
    M ∈ Finset.Ico (2^M.log2) (2*2^M.log2) ∧ L ∈ Finset.Ico (2^L.log2) (2*2^L.log2) ∧
    ((axis X 0.38).card:ℝ) ≤ 0.38*Real.log X ∧ ((axis X 0.70).card:ℝ) ≤ 0.70*Real.log X := by
  have logp : 0 ≤ Real.log X := Real.log_nonneg hX.le
  have belongs (n : ℕ) (hn : 0<n) : n ∈ Finset.Ico (2^n.log2) (2*2^n.log2) :=
    Finset.mem_Ico.mpr ⟨Nat.log2_self_le hn.ne',by simpa [pow_succ,Nat.mul_comm] using Nat.lt_log2_self (n:=n)⟩
  exact ⟨inside_axis hM hX hlog mcap (by norm_num [alpha,u,G,beta]),
    inside_axis hL hX hlog lcap (by norm_num [vmax]),belongs M hM,belongs L hL,
    by simpa [axis] using Nat.floor_le (by positivity : 0 ≤ 0.38*Real.log X),
    by simpa [axis] using Nat.floor_le (by positivity : 0 ≤ 0.70*Real.log X)⟩

end
end LegendreP2.NestedGeometry
