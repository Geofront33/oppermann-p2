import SmoothProfileRecurrence
import NarrowBandEnergy

/-! The first admissible marked rank and its parity tail are paid
separately. The remaining ranks are one exponential factorial bound. -/
namespace OppermannP2.JointPivotRankTail

open Finset Real
open LegendreP2.DyadicPrimeMass (Theta4)
open NarrowBandEnergy (harmonic factorialMoment harmonic_layer layer band_tail sum_by_rank factorialMoment_le)
open MarkedReciprocalEnergy (quotients)
open private marked_fibre from SmoothProfileRecurrence

noncomputable section

private theorem fixed_rank {P A : Finset ℕ} {M C w : ℝ} (mp : 0 < M) (hc : 77 ≤ C)
    (theta : Theta4) (tag : ℕ → ℕ) (weight : ℕ → ℝ)
    (support : ∀ m ∈ A, M ≤ (m:ℝ) ∧ (m:ℝ) ≤ 2*M ∧ (tag m).Prime ∧ tag m ∣ m ∧
      C ≤ log (tag m) ∧ |weight (tag m)| ≤ w)
    (squarefree : ∀ m ∈ A, Squarefree (m/tag m))
    (inBand : ∀ m ∈ A, (m/tag m).primeFactors ⊆ P)
    (k : ℕ) (rank : ∀ m ∈ A, (m/tag m).primeFactors.card = k) :
    4*M*(∑ m ∈ A,(weight (tag m)/(m:ℝ))^2) ≤ (2.004*w^2/C)*factorialMoment P k := by
  let dec (m : ℕ) := m/tag m
  let U := quotients A tag
  have bound := harmonic_layer P U k
    (fun a ha => by obtain ⟨m,hm,rfl⟩ := mem_image.mp ha; exact squarefree m hm)
    (fun a ha => by obtain ⟨m,hm,rfl⟩ := mem_image.mp ha; exact inBand m hm)
    (fun a ha => by obtain ⟨m,hm,rfl⟩ := mem_image.mp ha; exact rank m hm)
  rw [←sum_fiberwise_of_maps_to (t:=U) (fun m hm => mem_image_of_mem dec hm)
    (fun m => (weight (tag m)/(m:ℝ))^2),mul_sum]
  refine (sum_le_sum fun a ha => marked_fibre mp hc theta tag weight support ?_).trans ?_
  · obtain ⟨m,hm,rfl⟩ := mem_image.mp ha
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (squarefree m hm).ne_zero)
  · rw [←mul_sum]
    have cp : 0 < C := by linarith only [hc]
    exact mul_le_mul_of_nonneg_left bound (by positivity)

/-- A single exact-rank term and one factorial tail retain the leading
mark floor. The data for all larger ranks is a common weaker floor. -/
theorem marked_leading_and_tail {P A : Finset ℕ} {M C₁ C₂ w₁ w₂ mass : ℝ}
    (mp : 0 < M) (c₁ : 77 ≤ C₁) (c₂ : 77 ≤ C₂) (theta : Theta4)
    (tag : ℕ → ℕ) (weight : ℕ → ℝ) (k : ℕ) (primeMass : harmonic P ≤ mass)
    (support : ∀ m ∈ A, M ≤ (m:ℝ) ∧ (m:ℝ) ≤ 2*M ∧ (tag m).Prime ∧ tag m ∣ m)
    (squarefree : ∀ m ∈ A, Squarefree (m/tag m))
    (inBand : ∀ m ∈ A, (m/tag m).primeFactors ⊆ P)
    (ranks : ∀ m ∈ A, (m/tag m).primeFactors.card = k ∨ k+2 ≤ (m/tag m).primeFactors.card)
    (leading : ∀ m ∈ A, (m/tag m).primeFactors.card = k →
      C₁ ≤ log (tag m) ∧ |weight (tag m)| ≤ w₁)
    (tail : ∀ m ∈ A, k+2 ≤ (m/tag m).primeFactors.card →
      C₂ ≤ log (tag m) ∧ |weight (tag m)| ≤ w₂) :
    4*M*(∑ m ∈ A,(weight (tag m)/(m:ℝ))^2) ≤
      (2.004*w₁^2/C₁)*(mass^k/(k.factorial:ℝ)) +
      (2.004*w₂^2/C₂)*(mass^(k+2)/((k+2).factorial:ℝ)*exp mass) := by
  let r (m : ℕ) := (m/tag m).primeFactors.card
  let head := A.filter fun m => r m = k
  let rest := A.filter fun m => ¬r m = k
  let R := rest.image r
  let a := 2.004*w₁^2/C₁
  let b := 2.004*w₂^2/C₂
  have a0 : 0 ≤ a := by
    have cp : 0 < C₁ := by linarith only [c₁]
    unfold a
    positivity
  have b0 : 0 ≤ b := by
    have cp : 0 < C₂ := by linarith only [c₂]
    unfold b
    positivity
  have lead := fixed_rank mp c₁ theta tag weight (P:=P) (A:=head)
    (fun m hm => ⟨(support m (mem_filter.mp hm).1).1,
      (support m (mem_filter.mp hm).1).2.1,
      (support m (mem_filter.mp hm).1).2.2.1,
      (support m (mem_filter.mp hm).1).2.2.2,
      leading m (mem_filter.mp hm).1 (mem_filter.mp hm).2⟩)
    (fun m hm => squarefree m (mem_filter.mp hm).1)
    (fun m hm => inBand m (mem_filter.mp hm).1) k (fun _ hm => (mem_filter.mp hm).2)
  have rk (m : ℕ) (hm : m ∈ rest) : k+2 ≤ r m :=
    (ranks m (mem_filter.mp hm).1).resolve_left (mem_filter.mp hm).2
  have remaining : 4*M*(∑ m ∈ rest,(weight (tag m)/(m:ℝ))^2) ≤
      b*(mass^(k+2)/((k+2).factorial:ℝ)*exp mass) := by
    rw [sum_by_rank rest R r _ (fun _ hm => mem_image_of_mem r hm),mul_sum]
    refine (sum_le_sum fun j _ => fixed_rank (w:=w₂) mp c₂ theta tag weight (P:=P) (A:=layer rest r j)
      (fun m hm => ?_) (fun m hm => squarefree m (mem_filter.mp (mem_filter.mp hm).1).1)
      (fun m hm => inBand m (mem_filter.mp (mem_filter.mp hm).1).1) j (fun _ hm => (mem_filter.mp hm).2)).trans ?_
    · have inRest := (mem_filter.mp hm).1
      have inA := (mem_filter.mp inRest).1
      obtain ⟨lo,hi,p,d⟩ := support m inA
      exact ⟨lo,hi,p,d,tail m inA (rk m inRest)⟩
    · change (∑ j∈R,b*factorialMoment P j) ≤ _
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left _ b0
      apply band_tail P R primeMass (k+2)
      intro j hj
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hj
      exact rk m hm
  have part := (sum_filter_add_sum_filter_not A (fun m => r m=k) (fun m =>
    (weight (tag m)/(m:ℝ))^2)).symm
  rw [part,mul_add]
  exact add_le_add (lead.trans (mul_le_mul_of_nonneg_left (factorialMoment_le primeMass k) a0)) remaining

private theorem quotient_factors {m p : ℕ} (square : Squarefree m) (hp : p ∈ m.primeFactors) :
    (m/p).primeFactors = m.primeFactors.erase p := by
  obtain ⟨prime,divides,_⟩ := Nat.mem_primeFactors.mp hp
  have factor := Nat.mul_div_cancel' divides
  have sf := square.squarefree_of_dvd (Nat.div_dvd_of_dvd divides)
  have excluded : ¬p ∣ m/p := by
    intro bad
    have twice : p*p ∣ m := factor ▸ Nat.mul_dvd_mul_left p bad
    exact prime.ne_one (Nat.isUnit_iff.mp (square p twice))
  have one : p.primeFactors = {p} := by
    ext q
    simp only [mem_singleton]
    constructor
    · intro h
      exact ((Nat.dvd_prime prime).mp (Nat.mem_primeFactors.mp h).2.1).resolve_left
        (Nat.prime_of_mem_primeFactors h).ne_one
    · rintro rfl
      exact Nat.mem_primeFactors.mpr ⟨prime,dvd_refl _,prime.ne_zero⟩
  have read := Nat.primeFactors_mul prime.ne_zero sf.ne_zero
  rw [factor,one] at read
  ext q
  rw [mem_erase,read,mem_union,mem_singleton]
  exact ⟨fun inQ => ⟨fun same => excluded (same ▸ (Nat.mem_primeFactors.mp inQ).2.1),Or.inr inQ⟩,
    fun both => both.2.resolve_left both.1⟩

/-- Distinguish each of the k+1 primes once. The dyadic prime-square
estimate pays for the distinguished prime, and the other k primes pay
one ordinary factorial moment. -/
theorem ordinary_fixed_rank {P A : Finset ℕ} {M B : ℝ} (mp : 0 < M) (B0 : 0 ≤ B)
    (k : ℕ) (prime : ∀ p ∈ P, p.Prime)
    (box : ∀ m ∈ A, M ≤ (m:ℝ) ∧ (m:ℝ) ≤ 2*M)
    (square : ∀ m ∈ A, Squarefree m) (inside : ∀ m ∈ A, m.primeFactors ⊆ P)
    (rank : ∀ m ∈ A, m.primeFactors.card=k+1)
    (primeSquare : ∀ {Y : ℝ}, 0 < Y → ∀ S ⊆ P,
      (∀ p ∈ S, Y ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*Y) → (∑ p ∈ S, 1/(p:ℝ)^2) ≤ B/Y) :
    M*(∑ m ∈ A,1/(m:ℝ)^2) ≤ B*factorialMoment P k/(k+1:ℝ) := by
  classical
  let pairs := (A ×ˢ P).filter (fun z : ℕ×ℕ => z.2 ∣ z.1)
  let dec (z : ℕ×ℕ) := z.1/z.2
  let Q := pairs.image dec
  have read (z : ℕ×ℕ) (hz : z ∈ pairs) :
      z.1 ∈ A ∧ z.2 ∈ z.1.primeFactors ∧ z.2*dec z=z.1 := by
    obtain ⟨both,dvd⟩ := mem_filter.mp hz
    obtain ⟨m,p⟩ := mem_product.mp both
    exact ⟨m,Nat.mem_primeFactors.mpr ⟨prime _ p,dvd,(square _ m).ne_zero⟩,Nat.mul_div_cancel' dvd⟩
  have quotients : (∑ a∈Q,1/(a:ℝ)) ≤ factorialMoment P k := by
    apply harmonic_layer P Q k
    · intro a ha
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
      have ⟨hm,hp,_⟩ := read z hz
      exact (square _ hm).squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.mem_primeFactors.mp hp).2.1)
    · intro a ha
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
      have ⟨hm,hp,_⟩ := read z hz
      change (z.1/z.2).primeFactors ⊆ P
      rw [quotient_factors (square _ hm) hp]
      exact (erase_subset _ _).trans (inside _ hm)
    · intro a ha
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
      have ⟨hm,hp,_⟩ := read z hz
      change (z.1/z.2).primeFactors.card=k
      rw [quotient_factors (square _ hm) hp,card_erase_of_mem hp,rank _ hm]
      omega
  have counted : (∑ z∈pairs,1/(z.1:ℝ)^2) = ((k:ℝ)+1)*(∑ m∈A,1/(m:ℝ)^2) := by
    unfold pairs
    rw [sum_filter,sum_product,mul_sum]
    apply sum_congr rfl
    intro m hm
    rw [←sum_filter]
    have kept : (P.filter fun p => p ∣ m) = m.primeFactors := by
      ext p
      exact ⟨fun hp => Nat.mem_primeFactors.mpr ⟨prime _ (mem_filter.mp hp).1,
        (mem_filter.mp hp).2,(square _ hm).ne_zero⟩,
        fun hp => mem_filter.mpr ⟨inside _ hm hp,(Nat.mem_primeFactors.mp hp).2.1⟩⟩
    rw [kept]
    change (∑ _p∈m.primeFactors,1/(m:ℝ)^2) = _
    rw [sum_const,rank _ hm,nsmul_eq_mul,Nat.cast_succ]
  have fibreBound (a : ℕ) (ha : a ∈ Q) :
      M*(∑ z∈pairs.filter (fun z => dec z=a),1/(z.1:ℝ)^2) ≤ B*(1/(a:ℝ)) := by
    let F := pairs.filter fun z => dec z=a
    let S := F.image Prod.snd
    have ap : 0 < (a:ℝ) := by
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
      have info := read z hz
      have nz := (square z.1 info.1).ne_zero
      apply Nat.cast_pos.mpr
      by_contra! h
      have e : dec z=0 := Nat.eq_zero_of_le_zero h
      exact nz (by simpa only [e,mul_zero] using info.2.2.symm)
    have decomp (z : ℕ×ℕ) (hz : z ∈ F) : z.2*a=z.1 := by
      rw [←(mem_filter.mp hz).2]
      exact (read z (mem_filter.mp hz).1).2.2
    have inj : Set.InjOn Prod.snd (↑F : Set (ℕ×ℕ)) := by
      intro z hz w hw eq
      change z.2=w.2 at eq
      exact Prod.ext (by rw [←decomp z hz,←decomp w hw,eq]) eq
    have sub : S ⊆ P := by
      intro p hp
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
      have info := read z (mem_filter.mp hz).1
      exact inside _ info.1 info.2.1
    have within (p : ℕ) (hp : p ∈ S) : M/(a:ℝ) ≤ p ∧ (p:ℝ) ≤ 2*(M/(a:ℝ)) := by
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
      have eq : (z.2:ℝ)*(a:ℝ)=z.1 := by exact_mod_cast decomp z hz
      have ⟨low,high⟩ := box _ (read z (mem_filter.mp hz).1).1
      refine ⟨(div_le_iff₀ ap).mpr (eq ▸ low),?_⟩
      rw [←mul_div_assoc]
      exact (le_div_iff₀ ap).mpr (eq ▸ high)
    have cap := primeSquare (div_pos mp ap) S sub within
    calc
      _ = (M/(a:ℝ)^2)*(∑ p∈S,1/(p:ℝ)^2) := by
        rw [sum_image inj,mul_sum,mul_sum]
        apply sum_congr rfl
        intro z hz
        have eq : (z.2:ℝ)*(a:ℝ)=z.1 := by exact_mod_cast decomp z hz
        rw [←eq,mul_pow]
        ring
      _ ≤ (M/(a:ℝ)^2)*(B/(M/(a:ℝ))) := mul_le_mul_of_nonneg_left cap (by positivity)
      _ = _ := by field_simp [ap.ne',mp.ne']
  apply (le_div_iff₀ (by positivity : 0 < (k:ℝ)+1)).mpr
  calc
    _ = M*(∑ z∈pairs,1/(z.1:ℝ)^2) := by rw [counted]; ring
    _ = ∑ a∈Q,M*(∑ z∈pairs.filter (fun z => dec z=a),1/(z.1:ℝ)^2) := by
      rw [←mul_sum,sum_fiberwise_of_maps_to (fun z hz => mem_image_of_mem dec hz)]
    _ ≤ ∑ a∈Q,B*(1/(a:ℝ)) := sum_le_sum fibreBound
    _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left quotients B0

/-- An entire family with rank at least k+1 pays one exponential tail
of the square moment. No actual rank is evaluated during application. -/
theorem ordinary_rank_tail {P A : Finset ℕ} {M B mass : ℝ} (mp : 0 < M) (B0 : 0 ≤ B)
    (k : ℕ) (massBound : harmonic P ≤ mass) (prime : ∀ p ∈ P,p.Prime)
    (box : ∀ m ∈ A, M ≤ (m:ℝ) ∧ (m:ℝ) ≤ 2*M)
    (square : ∀ m ∈ A, Squarefree m) (inside : ∀ m ∈ A,m.primeFactors ⊆ P)
    (rank : ∀ m ∈ A,k+1 ≤ m.primeFactors.card)
    (primeSquare : ∀ {Y : ℝ}, 0 < Y → ∀ S ⊆ P,
      (∀ p ∈ S, Y ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*Y) → (∑ p ∈ S, 1/(p:ℝ)^2) ≤ B/Y) :
    M*(∑ m∈A,1/(m:ℝ)^2) ≤
      exp mass*min mass B*mass^k/((k+1).factorial:ℝ) := by
  classical
  let r (m : ℕ) := m.primeFactors.card
  let R := A.image r
  let T := R.image (fun j => j-1)
  have ranks (j : ℕ) (hj : j∈R) : k+1 ≤ j := by
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hj
    exact rank m hm
  have factorial : (((k+1).factorial:ℕ):ℝ) = ((k:ℝ)+1)*(k.factorial:ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    rfl
  have plain := NarrowBandEnergy.unmarked_energy P A R (fun m hm => (box m hm).1) square inside
    (fun m hm => mem_image_of_mem r hm)
  have first : M*(∑ m∈A,1/(m:ℝ)^2) ≤ exp mass*mass*mass^k/((k+1).factorial:ℝ) := by
    have grouped := band_tail P R massBound (k+1) ranks
    have cap : M*(∑ m∈A,1/(m:ℝ)^2) ≤ ∑ j∈R,factorialMoment P j := by linarith only [plain]
    refine (cap.trans grouped).trans_eq ?_
    rw [pow_succ]
    ring
  have second : M*(∑ m∈A,1/(m:ℝ)^2) ≤ exp mass*B*mass^k/((k+1).factorial:ℝ) := by
    have point (j : ℕ) (hj : j∈R) :
        M*(∑ m ∈ layer A r j,1/(m:ℝ)^2) ≤ (B/((k:ℝ)+1))*factorialMoment P (j-1) := by
      have actual : j-1+1=j := by have := ranks j hj; omega
      have fixed := ordinary_fixed_rank mp B0 (j-1) prime
        (fun m hm => box m (mem_filter.mp hm).1) (fun m hm => square m (mem_filter.mp hm).1)
        (fun m hm => inside m (mem_filter.mp hm).1)
        (fun m hm => ((mem_filter.mp hm).2 : r m=j).trans actual.symm) primeSquare
      have eq : (((j-1:ℕ):ℝ)+1) = (j:ℝ) := by exact_mod_cast actual
      rw [eq] at fixed
      have bigger : (k:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast ranks j hj
      refine fixed.trans ?_
      calc
        _ = (B/(j:ℝ))*factorialMoment P (j-1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left B0 (by positivity) bigger)
          (NarrowBandEnergy.factorialMoment_nonneg P (j-1))
    have inject : Set.InjOn (fun j : ℕ => j-1) R := by
      intro i hi j hj eq
      have := ranks i hi
      have := ranks j hj
      change i-1=j-1 at eq
      omega
    have tail := band_tail P T massBound k (by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      have := ranks i hi
      omega)
    rw [sum_by_rank A R r _ (fun _ hm => mem_image_of_mem r hm),mul_sum]
    calc
      _ ≤ ∑ j ∈ R,(B/((k:ℝ)+1))*factorialMoment P (j-1) := sum_le_sum point
      _ = (B/((k:ℝ)+1))*(∑ i∈T,factorialMoment P i) := by rw [←mul_sum]; exact congrArg _ (sum_image inject).symm
      _ ≤ (B/((k:ℝ)+1))*(mass^k/(k.factorial:ℝ)*exp mass) := mul_le_mul_of_nonneg_left tail (by positivity)
      _ = _ := by
        have kp : (0:ℝ)<k.factorial := by exact_mod_cast Nat.factorial_pos k
        rw [factorial]
        field_simp
  rcases le_total mass B with h|h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

#print axioms ordinary_rank_tail
#print axioms ordinary_fixed_rank
#print axioms marked_leading_and_tail

end
end OppermannP2.JointPivotRankTail
