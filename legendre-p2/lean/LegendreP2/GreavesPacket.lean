module

public import LegendreP2.GreavesGroups

@[expose] public section

namespace LegendreP2.Greaves
open Finset Real FiniteTriangle FiniteSieve
noncomputable section

/-- Retention probability removed from the block, with the original clamp. -/
def alpha (V Y right v : ℝ) := max 0 (min 1 (1-(v-V)/(Y-right)))

private theorem factor_upper {x t v c V Y : ℝ} (hrough : V≤x) (hx : x≤v)
    (ht : t≤c) (hc : c<Y) :
    min 1 ((x-V)/(Y-t)) ≤ 1-alpha V Y c v := by
  have den : 0<Y-c := by linarith
  have den' : 0<Y-t := by linarith
  have q0 : 0≤(v-V)/(Y-c) := div_nonneg (by linarith) den.le
  have ratio : (x-V)/(Y-t) ≤ (v-V)/(Y-c) :=
    (div_le_div_of_nonneg_right (by linarith) den'.le).trans
      (div_le_div_of_nonneg_left (by linarith) den (by linarith))
  unfold alpha
  rw [min_eq_right (by linarith : 1-(v-V)/(Y-c)≤1)]
  apply le_sub_iff_add_le.mpr
  rw [add_max]
  exact max_le (by linarith only [min_le_left 1 ((x-V)/(Y-t))])
    (by linarith only [ratio,min_le_right 1 ((x-V)/(Y-t))])

/-- Product of retained block factors, with primes not dividing the integer
contributing exactly one. -/
def packetFactor (B : Finset ℕ) (a : ℕ→ℝ) (m : ℕ) :=
  ∏ q∈B.filter (·∣m), (1-a q)

theorem packet_block (B : Finset ℕ) (a : ℝ) (m : ℕ) :
    packetFactor B (fun _ => a) m = softFactor B a m := by simp [packetFactor,softFactor]

theorem packet_union {B C : Finset ℕ} (h : Disjoint B C) (a : ℕ→ℝ) (m : ℕ) :
    packetFactor (B∪C) a m = packetFactor B a m * packetFactor C a m := by
  simp only [packetFactor,filter_union]
  apply prod_union
  exact h.mono (filter_subset (·∣m) B) (filter_subset (·∣m) C)

theorem score_strict_of_upper {q v : ℕ} (hq : q.Prime) (q2 : q≠2) (hv : q^128≤2^v) :
    q^128<2^v := by
  apply lt_of_le_of_ne hv
  intro e
  have d : q∣q^128 := dvd_pow_self q (by decide)
  rw [e] at d
  exact q2 ((Nat.dvd_prime Nat.prime_two).mp (hq.dvd_of_dvd_pow d) |>.resolve_left hq.ne_one)

/-- The actual distinct mark is excluded even at an integer logarithmic
endpoint: only the prime 2 can give an equality of these integral powers. -/
theorem packet_separates {p q k v : ℕ} (hq : q.Prime) (q2 : q≠2)
    (hqv : q^128≤2^v) (hvk : v≤k) (hkp : 2^k≤p^128) : q<p :=
  (Nat.pow_lt_pow_iff_left (by decide : 128≠0)).mp
    ((score_strict_of_upper hq q2 hqv).trans_le ((Nat.pow_le_pow_right (by decide) hvk).trans hkp))

theorem packet_charge {m p : ℕ} {B : Finset ℕ} {a : ℕ→ℝ} {V Y c k : ℝ}
    (mn : m≠0) (rr : ∀q∈m.primeFactors,V≤score q)
    (klo : k≤score p) (pc : score p≤c) (cy : c<Y)
    (pr : ∀q∈B,q.Prime) (before : ∀q∈B,q<p) (v : ℕ→ℝ)
    (height : ∀q∈B,score q≤v q) (rate : ∀q∈B,a q=alpha V Y c (v q)) :
    charge m.primeFactors (fun q => score q) V Y p ≤ (Y-k)*packetFactor B a m := by
  rw [charge, if_pos (pc.trans_lt cy),packetFactor]
  let small := B.filter (·∣m)
  let prev := m.primeFactors.filter (·<p)
  let f := fun q : ℕ => min 1 ((score q-V)/(Y-score p))
  have sub : small⊆prev := by
    intro q hq
    obtain ⟨i,d⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(pr q i).mem_primeFactors d mn,before q i⟩
  have fp {q : ℕ} (hq : q∈prev) : 0≤f q :=
    le_min (by norm_num) (div_nonneg (sub_nonneg.mpr (rr q (mem_filter.mp hq).1)) (by linarith))
  have smaller := prod_le_prod_of_subset_of_le_one₀ sub (f:=f) (fun q hq => fp hq) (fun q _ _ => min_le_left ..)
  have cmp := prod_le_prod₀ (s:=small) (f:=f) (g:=fun q=>1-a q) (fun q hq => fp (sub hq))
    (fun q hq => by
      obtain ⟨i,d⟩ := mem_filter.mp hq
      rw [rate q i]
      exact factor_upper (rr q ((pr q i).mem_primeFactors d mn)) (height q i) pc cy)
  have nn := prod_nonneg (s:=prev) (f:=f) (fun q hq => fp hq)
  exact mul_le_mul (by linarith) (smaller.trans cmp) nn (by linarith)

/-- Convert the mark modulus from the normalized weighted table back to its
actual sum over divisible integers, without assuming a separate count. -/
theorem marked_readout {Q n top p s : ℕ} {P : Finset ℕ} {w : ℕ→ℝ} {tb : Table}
    (h : WeightedSound Q n top P w tb) (pp : p.Prime) (sc : p^128≤2^s) (stop : s≤top)
    (no : ∀ q∈P, p.Coprime q) :
    (Q:ℝ)/H n * JointMass.multiples n p w ≤ (tb.pos s:ℝ)/p := by
  have ht := h p s pp.pos stop sc no true
  simp only [sign,Table.atSign,ite_true,mul_one,softMass] at ht
  apply (le_div_iff₀ (by exact_mod_cast pp.pos)).mpr
  calc
    _ = (Q:ℝ)*((p:ℝ)/H n*JointMass.multiples n p w) := by ring
    _ ≤ _ := ht

end
end LegendreP2.Greaves
