import OppermannP2.HalfTableRepricedPacked

/-! A factor-four projection of the packed D3 recurrence. Quarter-prime
stages only read table addresses with the same remainder modulo four. -/

namespace OppermannP2.HalfTable.Packed

open LegendreP2 FiniteSieve.SimdWords

def expandQuarter (w : Rows) : Table := fun b s => read w b ((s+3)/4)

private theorem expand_at (w : Rows) (b : Bool) (s : ℕ) :
    expandQuarter w b (4*s) = read w b s := by
  unfold expandQuarter
  congr 1
  omega

private theorem partial_scaled (w : Rows) (m s v : ℕ) (cap : Option ℕ) (b : Bool) (j : ℕ) :
    partialWord (expandQuarter w) m cap (4*s) (4*v) b j = partialWord (read w) m cap s v b j := by
  induction j with
  | zero => exact expand_at w b s
  | succ j ih =>
    simp only [partialWord.eq_2, ih]
    rw [show 4*s+(j+1)*(4*v)=4*(s+(j+1)*v) by ring,expand_at]

private theorem best_scaled (w : Rows) (m s v : ℕ) (cap : Option ℕ) (b : Bool) (j : ℕ) :
    best (expandQuarter w) m cap (4*s) (4*v) b j = best (read w) m cap s v b j := by
  induction j with
  | zero => simp only [best.eq_1,candidate,partial_scaled]
  | succ j ih => simp only [best.eq_2,ih,candidate,partial_scaled]

theorem next_quarter (w : Rows) (e v m : ℕ) (cap : Option ℕ) (b : Bool) (s : ℕ) :
    HalfTable.next (4*e+1) (4*v) m cap (expandQuarter w) b (4*s) =
      HalfTable.next (e+1) v m cap (read w) b s := by
  simp only [next_eq_best,best_scaled,lastOrder,Nat.add_sub_cancel]
  rw [← Nat.mul_sub, Nat.mul_div_mul_left _ _ (by decide)]

theorem Bounds.expand_at_quarters {offset n A e : ℕ} {P : Finset ℕ} {w : Rows} {t : Table}
    (old : Bounds offset n A (4*e+1) P t)
    (aligned : ∀ k≤e, ∀ b, t b (4*k)=read w b k) :
    Bounds offset n A (4*e+1) P (expandQuarter w) := by
  intro d s positive tall fits
  let k := (s+3)/4
  have leK : k≤e := by unfold k; omega
  have higher : s≤4*k := by unfold k; omega
  have bounds := old d (4*k) positive (tall.trans (Nat.pow_le_pow_right (by decide) higher))
    (show 4*k<4*e+1 by omega)
  rw [aligned k leK false,aligned k leK true] at bounds
  exact bounds

def stepQuarter4 (L a : ℕ) (w : Rows) : Option Rows :=
  if quarterCharge a < scale then stage L (a+1) (quarterCharge a) none w else none

def runQuarter4 (L start : ℕ) : ℕ → Rows → Option Rows
  | 0,w => some w
  | k+1,w => (runQuarter4 L start k w).bind (stepQuarter4 L (start+k))

private theorem runQuarter4_append (L start a b : ℕ) (w : Rows) :
    runQuarter4 L start (a+b) w =
      (runQuarter4 L start a w).bind (runQuarter4 L (start+a) b) := by
  induction b with
  | zero => simp [runQuarter4]
  | succ b ih =>
    rw [Nat.add_succ,runQuarter4.eq_2,ih,Option.bind_assoc]
    congr 1
    funext x
    rw [runQuarter4.eq_2,Nat.add_assoc start a b]

theorem runQuarter4_join (L start a b : ℕ) (w x y : Rows)
    (first : runQuarter4 L start a w=some x) (last : runQuarter4 L (start+a) b x=some y) :
    runQuarter4 L start (a+b) w=some y := by
  simpa only [runQuarter4_append,first,Option.bind_some] using last

theorem stepQuarter4_sound {offset n A e a : ℕ} {w r : Rows}
    (ha : 88 ≤ a) (old : Bounds offset n A (4*e+1) (quarterPrefix a) (expandQuarter w))
    (run : stepQuarter4 (e+1) a w=some r) :
    Bounds offset n A (4*e+1) (quarterPrefix (a+1)) (expandQuarter r) := by
  by_cases fits : quarterCharge a < scale
  · have packed : stage (e+1) (a+1) (quarterCharge a) none w=some r :=
      by simpa only [stepQuarter4,ite_eq_left fits] using run
    have mass := quarterCharge_sound ha
    simp only [one_div] at mass
    apply Bounds.expand_at_quarters (nextWide_sound_of_charge ha mass fits old)
    intro k hk up
    rw [next_quarter,stage_digits (Nat.succ_pos _) packed up (Nat.lt_succ_of_le hk)]
  · simp only [stepQuarter4,ite_eq_right fits] at run
    cases run

theorem runQuarter4_sound {offset n A e start count : ℕ} {w r : Rows}
    (small : 88 ≤ start) (old : Bounds offset n A (4*e+1) (quarterPrefix start) (expandQuarter w))
    (run : runQuarter4 (e+1) start count w=some r) :
    Bounds offset n A (4*e+1) (quarterPrefix (start+count)) (expandQuarter r) := by
  induction count generalizing r with
  | zero =>
    obtain rfl : w=r := by simpa [runQuarter4] using run
    simpa using old
  | succ k ih =>
    rw [runQuarter4,Option.bind_eq_some_iff] at run
    obtain ⟨t,prior,step⟩ := run
    simpa only [Nat.add_assoc] using stepQuarter4_sound (show 88 ≤ start+k by omega) (ih prior) step

def selectFourth : ℕ → ℕ → ℕ
  | 0,_ => 0
  | count+1,w => digit w 0+radix*selectFourth count (drop w 4)

theorem selectFourth_digit {count k : ℕ} (w : ℕ) (fits : k<count) :
    digit (selectFourth count w) k = digit w (4*k) := by
  induction count generalizing k w with
  | zero => omega
  | succ count ih =>
    cases k with
    | zero =>
      rw [selectFourth, digit_zero, Nat.mul_zero, Nat.add_mod, Nat.mul_mod, Nat.mod_self, zero_mul,
        Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt (digit_lt _ _)]
      exact Nat.mod_eq_of_lt (digit_lt _ _)
    | succ k =>
      rw [selectFourth,digit_succ,Nat.add_mul_div_left _ _ (by decide : 0<radix),
        Nat.div_eq_of_lt (digit_lt _ _),Nat.zero_add,ih _ (by omega),digit_drop]
      congr 1
      omega

def selectRows (count : ℕ) (w : Rows) : Rows :=
  (selectFourth count w.1,selectFourth count w.2)

theorem selectRows_sound {offset n A e : ℕ} {P : Finset ℕ} {w : Rows}
    (old : Bounds offset n A (4*e+1) P (read w)) :
    Bounds offset n A (4*e+1) P (expandQuarter (selectRows (e+1) w)) := by
  apply Bounds.expand_at_quarters old
  intro k hk up
  cases up <;> exact (selectFourth_digit _ (Nat.lt_succ_of_le hk)).symm

#print axioms runQuarter4_sound
#print axioms selectRows_sound

end OppermannP2.HalfTable.Packed
