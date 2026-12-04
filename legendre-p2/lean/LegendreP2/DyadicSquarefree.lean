module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic

@[expose] public section

namespace LegendreP2.DyadicSquarefree
open Finset
noncomputable section

private def sift (S : Finset ℕ) (d : ℕ) (qs : List ℕ) :=
  S.filter fun n => d∣n ∧ ∀ q∈qs,¬q∣n

private def density : List ℕ → ℕ → ℝ
  | [], d => (d:ℝ)⁻¹
  | q::qs,d => density qs d-density qs (d.lcm q)

private theorem empty_count {a b : ℝ} (ab : a≤b) (d : ℕ) (hd : 0<d) :
    ((sift (Ico ⌈a⌉₊ ⌈b⌉₊) d []).card:ℝ) = (⌈b/d⌉₊:ℝ)-(⌈a/d⌉₊:ℝ) := by
  have p : 0<(d:ℝ) := by exact_mod_cast hd
  have image : sift (Ico ⌈a⌉₊ ⌈b⌉₊) d [] =
      (Ico ⌈a/d⌉₊ ⌈b/d⌉₊).image (fun k:ℕ => k*d) := by
    ext n
    simp only [sift,mem_filter,mem_Ico,Nat.ceil_le,Nat.lt_ceil,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,mem_image]
    constructor
    · rintro ⟨⟨lo,hi⟩,k,rfl⟩
      refine ⟨k,⟨(div_le_iff₀ p).mpr ?_,(lt_div_iff₀ p).mpr ?_⟩,Nat.mul_comm ..⟩
      · simpa [Nat.cast_mul,mul_comm] using lo
      · simpa [Nat.cast_mul,mul_comm] using hi
    · rintro ⟨k,⟨lo,hi⟩,rfl⟩
      exact ⟨⟨by simpa using (div_le_iff₀ p).mp lo,by simpa using (lt_div_iff₀ p).mp hi⟩,dvd_mul_left ..⟩
  rw [image,Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right hd h),
    Nat.card_Ico,Nat.cast_sub (Nat.ceil_mono (div_le_div_of_nonneg_right ab p.le))]

private theorem count_error (S : Finset ℕ) (H : ℝ)
    (base : ∀ d : ℕ,0<d → |((sift S d []).card:ℝ)-H*(d:ℝ)⁻¹|≤1)
    (qs : List ℕ) (pos : ∀ q∈qs,0<q) (d : ℕ) (hd : 0<d) :
    |((sift S d qs).card:ℝ)-H*density qs d| ≤ 2^qs.length := by
  induction qs generalizing d with
  | nil => simpa only [density,List.length_nil,pow_zero] using base d hd
  | cons q qs ih =>
    have sat (n : ℕ) : d.lcm q∣n ↔ d∣n ∧ q∣n :=
      ⟨fun h => ⟨(Nat.dvd_lcm_left ..).trans h,(Nat.dvd_lcm_right ..).trans h⟩,
       fun h => Nat.lcm_dvd h.1 h.2⟩
    have sub : sift S (d.lcm q) qs ⊆ sift S d qs := by
      intro n hn
      simp only [sift,mem_filter,sat] at hn ⊢
      exact ⟨hn.1,hn.2.1.1,hn.2.2⟩
    have split : sift S d (q::qs)=sift S d qs \ sift S (d.lcm q) qs := by
      ext n
      simp only [sift,mem_filter,mem_sdiff,List.forall_mem_cons,sat]
      tauto
    have hp := pos q (List.mem_cons_self ..)
    have tail := fun r hr => pos r (List.mem_cons_of_mem _ hr)
    obtain ⟨v,w⟩ := abs_le.mp (ih tail d hd)
    obtain ⟨l,u⟩ := abs_le.mp (ih tail (d.lcm q) (Nat.lcm_pos hd hp))
    rw [split,Finset.card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
    simp only [density,List.length_cons,pow_succ]
    apply abs_le.mpr
    constructor <;> linarith only [v,w,l,u]

/-- Every translated half-open interval, including the nonintegral endpoints
obtained after dividing the preceding interval by a marked prime. -/
theorem squarefree_interval {a b : ℝ} (ha : 0≤a) (ab : a≤b) :
    (((Ico ⌈a⌉₊ ⌈b⌉₊).filter Squarefree).card:ℝ) ≤ 0.622*(b-a)+32 := by
  let S : Finset ℕ := Ico ⌈a⌉₊ ⌈b⌉₊
  let qs : List ℕ := [4,9,25,49,121]
  have sub : S.filter Squarefree ⊆ sift S 1 qs := by
    intro m hm
    obtain ⟨hm,sq⟩ := mem_filter.mp hm
    apply mem_filter.mpr
    refine ⟨hm,one_dvd _,?_⟩
    intro q hq hdiv
    have notSquare (p : ℕ) (hp : p≠1) (hs : p*p=q) : False := hp (Nat.isUnit_iff.mp (sq p (hs ▸ hdiv)))
    simp only [qs,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact notSquare 2 (by decide) rfl
    · exact notSquare 3 (by decide) rfl
    · exact notSquare 5 (by decide) rfl
    · exact notSquare 7 (by decide) rfl
    · exact notSquare 11 (by decide) rfl
  have rho : density qs 1≤0.622 := by norm_num [density,qs,Nat.lcm]
  have base (d : ℕ) (hd : 0<d) : |((sift S d []).card:ℝ)-(b-a)*(d:ℝ)⁻¹|≤1 := by
    rw [empty_count ab d hd]
    have pd : 0<(d:ℝ) := by exact_mod_cast hd
    have a₁ := Nat.le_ceil (a/d)
    have a₂ := Nat.ceil_lt_add_one (div_nonneg ha pd.le)
    have b₁ := Nat.le_ceil (b/d)
    have b₂ := Nat.ceil_lt_add_one (div_nonneg (ha.trans ab) pd.le)
    simp only [div_eq_mul_inv] at a₁ a₂ b₁ b₂ ⊢
    exact abs_le.mpr ⟨by linarith only [b₁,a₂],by linarith only [b₂,a₁]⟩
  have up := (abs_le.mp (count_error S (b-a) base qs (by simp [qs]) 1 (by decide))).2
  have card : ((S.filter Squarefree).card:ℝ)≤(sift S 1 qs).card := by exact_mod_cast card_le_card sub
  change ((S.filter Squarefree).card:ℝ) ≤ _
  have size : (2:ℝ)^qs.length=32 := by norm_num [qs]
  rw [size] at up
  linarith only [up,card,mul_le_mul_of_nonneg_left rho (sub_nonneg.mpr ab)]

theorem squarefree_density {M : ℕ} (large : 32768≤M) :
    (((Ico M (2*M)).filter Squarefree).card:ℝ)≤0.623*M := by
  have bound : (32768:ℝ)≤M := by exact_mod_cast large
  have h := squarefree_interval (a:=(M:ℝ)) (b:=((2*M:ℕ):ℝ)) (by positivity) (by push_cast; linarith)
  rw [Nat.ceil_natCast,Nat.ceil_natCast] at h
  push_cast at h
  linarith only [h,bound]

end
end LegendreP2.DyadicSquarefree
