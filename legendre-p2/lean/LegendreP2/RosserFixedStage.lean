module

public import LegendreP2.RosserImplicitPacket

@[expose] public section

namespace LegendreP2.Rosser.Groups
open Finset BlockSieve
noncomputable section

def qmul (a b : ℕ) := Elementary.up (a*b) Q

theorem frac_qmul (a b : ℕ) : frac a*frac b≤frac (qmul a b) := by
  have h:=DyadicBlockMachine.coeff_up (a*b) Q qpos
  unfold qmul frac
  rw [Nat.cast_mul] at h
  calc
    _ = ((a:ℝ)*b/Q)/Q := by ring
    _ ≤ _ := div_le_div_of_nonneg_right h (Nat.cast_nonneg Q)

/-- Count of retained layers, including layer zero. An early stop prices all
remaining layers, including the first omitted cardinality. -/
def stop (c : Packet) (i : ℕ) : Bool :=
  c.ell (i+1)==0 || (decide (1 ≤ i ∧ i < 17) && c.ell (i+1)==1)

def terms (c : Packet) : ℕ :=
  (((List.range 18).find? (stop c)).map (·+1)).getD 19

def pad (c : Packet) (M t : ℕ) : ℕ :=
  if t=19 then if c.tail then Elementary.up (M*c.ell 18) (18*Q) else 0
  else Elementary.up (M*c.ell t*(t+1)) (Q*t)

theorem terms_bounds (c : Packet) : 1≤terms c ∧ terms c≤19 := by
  unfold terms
  generalize h:(List.range 18).find? (stop c)=someIdx
  cases someIdx with
  | none=>decide
  | some n=>
    have lt:=List.mem_range.mp (List.mem_of_find?_eq_some h)
    simp;omega

theorem pad_sound {c : Packet} {B : Finset ℕ} (hc:c.Sound B) (M t N : ℕ)
    (tp:1≤t) (tl:t≤19) :
    frac M*(∑i∈Ico t N,coeff B i)≤frac (pad c M t) := by
  have pq:0<(Q:ℝ):=Nat.cast_pos.mpr qpos
  have nn:=frac_nonnegative M
  by_cases full:t=19
  · subst t
    cases h:c.tail with
    | true=>
      simp only [pad,h,if_true]
      have th:=tail B hc.mass (m:=18) (by decide) N
      have bound:=mul_le_mul_of_nonneg_left (th.trans (div_le_div_of_nonneg_right (hc.coeff 18 (by decide)) (by positivity))) nn
      apply bound.trans
      have ceil:=DyadicBlockMachine.coeff_up (M*c.ell 18) (18*Q) (by positivity [qpos])
      push_cast at ceil
      unfold frac
      calc
        _ = ((M:ℝ)*↑(c.ell 18)/(18*Q))/Q := by ring
        _ ≤ _ := div_le_div_of_nonneg_right ceil pq.le
    | false=>
      have card:=hc.finite h
      have zero: (∑i∈Ico 19 N,coeff B i)=0 := by
        apply sum_eq_zero;intro i hi
        have big:B.card < i:=by have hi':=mem_Ico.mp hi;omega
        simp [coeff,powersetCard_eq_empty.mpr big]
      simp [zero,pad,h,frac]
  · rw [pad,if_neg full]
    have lt:t≤18:=by omega
    have rt:0<(t:ℝ):=Nat.cast_pos.mpr tp
    apply (mul_le_mul_of_nonneg_left ((tail_from B hc.mass tp N).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hc.coeff t lt) (by positivity)) rt.le)) nn).trans
    have ceil:=DyadicBlockMachine.coeff_up (M*c.ell t*(t+1)) (Q*t) (Nat.mul_pos qpos tp)
    push_cast at ceil
    unfold frac
    calc
      _ = ((M:ℝ)*↑(c.ell t)*((t:ℝ)+1)/(Q*t))/Q := by ring
      _ ≤ _ := div_le_div_of_nonneg_right ceil pq.le

def price (c : Packet) (old : ℕ→ℕ) (penalty : Bool) (k i : ℕ) : ℕ :=
  if i≤k then qmul (c.ell i) (old i) else if penalty && decide (i=k+1) then c.fail i else 0

def total (c : Packet) (old : ℕ→ℕ) (penalty : Bool) (k M : ℕ) : ℕ :=
  let t:=terms c
  (∑i∈range t,price c old penalty k i)+pad c M t

theorem total_sound {c : Packet} {B : Finset ℕ} (hc:c.Sound B) (old : ℕ→ℝ) (major : ℕ→ℕ)
    (penalty : Bool) (k M : ℕ) (well : ∀i≤k,old i≤frac (major i))
    (maximum : ∀i≤k,old i≤frac M) (pen: (if penalty then 1 else 0:ℝ)≤frac M) :
    (∑i∈range (k+2),atom B old penalty k i)≤frac (total c major penalty k M) := by
  let t:=terms c
  have bnd:=terms_bounds c
  have t1:t-1+1=t:=by dsimp [t];omega
  have head (i : ℕ) (hi:i≤t-1) : atom B old penalty k i≤frac (price c major penalty k i) := by
    have n:i≤18:=by dsimp [t] at hi;omega
    by_cases l:i≤k
    · simp only [atom,price,if_pos l]
      exact (mul_le_mul_of_nonneg_left (well i l) (coeff_nonnegative B i)).trans
        ((mul_le_mul_of_nonneg_right (hc.coeff i n) (frac_nonnegative _)).trans (frac_qmul ..))
    · simp only [atom,price,if_neg l];split
      next h=>
        have eq:=of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
        subst i;exact hc.failure k (by omega)
      next=>simp [frac]
  have tailP:=pad_sound hc M t (k+2) bnd.1 bnd.2
  have cut:=truncate B old penalty k (t-1) (fun i=>frac (price c major penalty k i)) head
    (fun _=>frac_nonnegative _) (fun i=>atom_le hc.prime old (maximum i) penalty pen)
    (frac_nonnegative M) (frac_nonnegative (pad c M t)) (by rwa [t1])
  rw [t1] at cut
  refine cut.trans_eq ?_
  simp [total,t,frac,Nat.cast_sum,add_div,Finset.sum_div]

end
end LegendreP2.Rosser.Groups
