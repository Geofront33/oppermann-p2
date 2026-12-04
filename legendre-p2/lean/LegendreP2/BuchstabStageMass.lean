module

public import LegendreP2.BuchstabStages
public import LegendreP2.BuchstabTwoCutPhysical

@[expose] public section

namespace LegendreP2.BuchstabTwoCut
open FiniteSieve FiniteTriangle
noncomputable section

def severalMarks (n J Y base : ℕ) (w : ℕ→ℕ) : List ℕ → ℝ
  | [] => factorMarks n (2^base) w
  | r::rs =>
    factorMarks n (2^base) (fun k=>w k - rebate J Y (128*r) k) +
    severalMarks n J Y r (rebate J Y (128*r)) rs

private theorem score_ge_power {p : ℕ} (pr : p.Prime) (r : ℕ) :
    128*r≤smallScore p ↔ 2^r≤p := by
  rw [←not_lt,←not_lt (a:=p)]
  apply not_congr
  rw [smallScore,Nat.log2_lt (pow_ne_zero _ pr.ne_zero)]
  rw [show 2^(128*r)=(2^r)^128 by rw [←pow_mul,Nat.mul_comm]]
  exact Nat.pow_lt_pow_iff_left (by decide)

private theorem pass_rough {n m base : ℕ} (inBase : m∈Richert.rough n (2^base:ℕ)) (r : ℕ) :
    passes m (128*r)=true ↔ m∈Richert.rough n (2^r:ℕ) := by
  have it := (Finset.mem_filter.mp inBase).1
  rw [passes_iff]
  constructor
  · intro allP
    apply Finset.mem_filter.mpr ⟨it,?_⟩
    intro p hp
    exact Nat.cast_le.mpr ((score_ge_power (Nat.prime_of_mem_primeFactors hp) r).mp (allP p hp))
  · intro h p hp
    exact (score_ge_power (Nat.prime_of_mem_primeFactors hp) r).mpr (Nat.cast_le.mp ((Finset.mem_filter.mp h).2 p hp))

private theorem rough_subset (n : ℕ) {a b : ℕ} (ab : a≤b) :
    Richert.rough n (2^b:ℕ) ⊆ Richert.rough n (2^a:ℕ) := by
  intro m hm
  obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hm
  apply Finset.mem_filter.mpr ⟨hi,?_⟩
  exact fun q hq=>le_trans (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) ab)) (hp q hq)

theorem severalMarks_eq (n J Y base : ℕ) (w : ℕ→ℕ) (rs : List ℕ)
    (asc : (base::rs).Pairwise (·≤·)) :
    (∑ m∈Richert.rough n (2^base:ℕ),g n m*(stages J Y m w (rs.map (128*·)):ℝ)) =
      severalMarks n J Y base w rs := by
  classical
  induction rs generalizing base w with
  | nil => rfl
  | cons r rs ih =>
    let S := Richert.rough n (2^base:ℕ)
    let T := Richert.rough n (2^r:ℕ)
    have sub := rough_subset n ((List.pairwise_cons.mp asc).1 r List.mem_cons_self)
    have eq : S.filter (·∈T) = T := by
      ext m; simp only [Finset.mem_filter]; exact ⟨And.right,fun h=>⟨sub h,h⟩⟩
    let a (m : ℕ) := ∑ p∈m.primeFactors,(w (smallScore p)-rebate J Y (128*r) (smallScore p))
    let b (m : ℕ) := stages J Y m (rebate J Y (128*r)) (rs.map (128*·))
    calc
      _ = ∑ m∈S,(g n m*(a m:ℝ)+if m∈T then g n m*(b m:ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro m hm
        change g n m * ((a m+if passes m (128*r) then b m else 0:ℕ):ℝ) = _
        by_cases ok : passes m (128*r)=true
        · have ok' : m∈T := (pass_rough hm r).mp ok
          simp [ok,ok',mul_add]
        · have ok' : m∉T := mt (pass_rough hm r).mpr ok
          simp [ok,ok']
      _ = (∑ m∈S,g n m*(a m:ℝ)) + ∑ m∈T,g n m*(b m:ℝ) := by
        rw [Finset.sum_add_distrib,←Finset.sum_filter,eq]
      _ = _ := congrArg (fun t:ℝ=>(∑ m∈S,g n m*(a m:ℝ))+t) (ih r _ (List.pairwise_cons.mp asc).2)

/-- Squarefree survivors with three distinct factors have nonpositive weight.
The exact coefficient on the nonsquarefree loss also permits Y above J/2. -/
theorem inSquare_of_stages {n J Y base : ℕ} (rs : List ℕ)
    (asc : (base::rs).Pairwise (·≤·))
    (bounds : ∀ r∈rs,J≤2*Y+128*r ∧ 128*r≤Y)
    (hn : 1≤n) (basePos : 0<base) (hY : 0<Y) (hi : ((n+1)^2)^128≤2^J)
    (margin : let lam : ℝ := ((3*Y-J:ℕ):ℝ)/Y
      lam*(2*(2*(n:ℝ)/(((2^base:ℕ):ℝ)-1)+2*((n^2+2*n:ℕ):ℝ)^(1/3:ℝ))) <
        lam*(∑ m∈Richert.rough n (2^base:ℕ),g n m)-
          severalMarks n J Y base (fun k=>Y-k) rs/Y) : InSquare n := by
  classical
  let S := Richert.rough n (2^base:ℕ)
  let bad := S.filter (fun m=>¬Squarefree m)
  let L : ℝ := (3*Y-J:ℕ)
  let D (m:ℕ) := stages J Y m (fun k=>Y-k) (rs.map (128*·))
  have hL : 0≤L := Nat.cast_nonneg _
  have inI {m : ℕ} (hm : m∈S) := Finset.mem_Ioo.mp (Finset.mem_filter.mp hm).1
  have count := SquareLoss.rough_nonsquarefree_card
    (by exact_mod_cast (Nat.one_lt_two_pow basePos.ne') : (1:ℝ)<((2^base:ℕ):ℝ)) bad
    (fun m hm=>inI (Finset.mem_filter.mp hm).1) (by
      intro m hm p hp hd
      have hmem := (Finset.mem_filter.mp hm).1
      exact (Finset.mem_filter.mp hmem).2 p (hp.mem_primeFactors hd (by have := (inI hmem).1; omega)))
    (fun _ hm=>(Finset.mem_filter.mp hm).2)
  by_contra absent
  have one (m : ℕ) (hm : m∈S) :
      L*g n m - g n m*(D m:ℝ) ≤ if ¬Squarefree m then 2*L else 0 := by
    have hwt : 0≤g n m ∧ g n m≤2 := by
      rw [g_eq_manuscript]
      have h : 0≤2*|(m:ℝ)-center n|/H n := by unfold H; positivity
      constructor
      · positivity
      · have := max_le (by norm_num : (0:ℝ)≤1) (show 1-2*|(m:ℝ)-center n|/H n≤1 by linarith)
        linarith
    obtain ⟨left,right⟩ := inI hm
    have gt : 1<m := lt_of_le_of_lt (Nat.pow_pos (by omega : 0<n) : 0<n^2) left
    by_cases hs : Squarefree m
    · rw [if_neg (not_not.mpr hs)]
      have size : 3≤m.primeFactors.card := by
        change _≤m.primeFactorsList.toFinset.card
        rw [List.toFinset_card_of_nodup hs.nodup_primeFactorsList]
        by_contra! neg
        apply absent
        refine ⟨m,left,right,(p2_iff_length (by omega)).2 ⟨?_,by omega⟩⟩
        by_contra! hempty
        have eq : m.primeFactorsList=[] := List.length_eq_zero_iff.mp (by omega)
        have hprod := Nat.prod_primeFactorsList (show m≠0 by omega)
        simp [eq] at hprod; omega
      have sorted : (rs.map (128*·)).Pairwise (·≤·) :=
        (List.pairwise_map.mpr ((List.pairwise_cons.mp asc).2.imp fun hab=>Nat.mul_le_mul_left 128 hab))
      have bounded : ∀ r∈rs.map (128*·),J≤2*Y+r ∧ r≤Y := by
        intro r hr; obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hr; exact bounds k hk
      have t := stages_threshold _ sorted bounded hs size ((Nat.pow_le_pow_left right.le _).trans hi)
      have val : L≤D m := by dsimp only [L,D]; exact_mod_cast t
      linarith only [mul_le_mul_of_nonneg_left val hwt.1]
    · rw [if_pos hs]
      have nn := mul_nonneg hwt.1 (Nat.cast_nonneg (D m):0≤(D m:ℝ))
      linarith only [mul_le_mul_of_nonneg_right hwt.2 hL,nn]
  have total := Finset.sum_le_sum one
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_filter] at total
  change L*(∑ m∈S,g n m) - (∑ m∈Richert.rough n (2^base:ℕ),g n m*(D m:ℝ)) ≤ ∑ _m∈bad,2*L at total
  rw [show (∑ m∈Richert.rough n (2^base:ℕ),g n m*(D m:ℝ))=_ from severalMarks_eq n J Y base _ rs asc,
    Finset.sum_const,nsmul_eq_mul] at total
  have bound := total.trans (show (bad.card:ℝ)*(2*L)≤ _ from
    (by calc _ = (2*L)*(bad.card:ℝ) := by ring
             _ ≤ _ := mul_le_mul_of_nonneg_left count (by positivity : 0≤2*L)))
  have scaled := div_le_div_of_nonneg_right bound (Nat.cast_nonneg Y)
  change L/Y*(2*(2*(n:ℝ)/(((2^base:ℕ):ℝ)-1)+2*((n^2+2*n:ℕ):ℝ)^(1/3:ℝ))) <
    L/Y*(∑ m∈S,g n m) - severalMarks n J Y base (fun k=>Y-k) rs/Y at margin
  apply (not_lt_of_ge _ margin)
  calc
    _ = (L*(∑ m∈S,g n m)-severalMarks n J Y base (fun k=>Y-k) rs)/Y := by ring
    _ ≤ _ := scaled
    _ = _ := by ring
end
end LegendreP2.BuchstabTwoCut
