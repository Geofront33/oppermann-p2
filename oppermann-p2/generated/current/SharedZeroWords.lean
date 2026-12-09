import SharedFeeGeometry
import LegendreP2.Elementary

/-! The same raw words supply the physical quote comparison and the prime
mass calculation. The denominator appears only after combining the two ends. -/

namespace OppermannP2.FiniteFeeChord.Zero800

open LegendreP2.Elementary (up)

def reference : ℕ := 51200
def maxRow : ℕ := 551
def headSplit : ℕ := 15522
def firstScore : ℕ := 1792
def rowLo (j : ℕ) : ℕ := 33536+32*j
def rowHeight (j : ℕ) : ℕ := rowLo j+32
def tailStart : ℕ := 34+headSplit
def physical (j k : ℕ) : ℕ := shiftedAddress reference (rowLo j) k
def tailOffset (j : ℕ) : ℕ := 32*(maxRow-j)

def numerator (a b : ℕ) (head0 head1 tail : ℕ → ℕ) (j k : ℕ) : ℕ :=
  if k < headSplit then (b-j)*head0 k+(j-a)*head1 k
  else if k < rowHeight j then (b-a)*tail (tailOffset j+(k-headSplit))
  else 0

def fee (a b : ℕ) (head0 head1 tail : ℕ → ℕ) (j k : ℕ) : ℕ :=
  up (numerator a b head0 head1 tail j k) ((b-a)*rowHeight j)

theorem head_room {j : ℕ} (live : j ≤ maxRow) :
    rowLo j ≤ reference ∧ 2*headSplit+32 ≤ rowLo j ∧ headSplit+32 ≤ rowLo j := by
  unfold maxRow at live
  unfold rowLo reference headSplit
  omega

theorem physical_tail_index {j k : ℕ} (live : j ≤ maxRow) (high : headSplit ≤ k) :
    physical j k=tailStart+(tailOffset j+(k-headSplit)) := by
  unfold maxRow at live
  unfold physical shiftedAddress rowLo reference tailStart tailOffset maxRow headSplit at *
  omega

theorem physical_live {j k : ℕ} (live : j ≤ maxRow) (score : k < rowHeight j) :
    physical j k+31 ≤ reference+511 := by
  unfold maxRow at live
  simp only [physical, shiftedAddress, rowLo, rowHeight, reference] at *
  omega

theorem raw_paid {a b j k : ℕ} {head0 head1 tail : ℕ → ℕ} {raw : ℤ} (width : a < b)
    (quoted : ((b-a:ℕ):ℤ)*raw ≤ (numerator a b head0 head1 tail j k:ℤ)) :
    raw ≤ ((rowHeight j*fee a b head0 head1 tail j k:ℕ):ℤ) := by
  have scale : 0 < b-a := Nat.sub_pos_of_lt width
  have positive : 0 < rowHeight j := by unfold rowHeight rowLo; omega
  have paid : numerator a b head0 head1 tail j k ≤
      ((b-a)*rowHeight j)*fee a b head0 head1 tail j k :=
    (ceilDiv_le_iff_le_mul (Nat.mul_pos scale positive)).mp le_rfl
  have cast : (numerator a b head0 head1 tail j k:ℤ) ≤
      ((b-a:ℕ):ℤ)*((rowHeight j*fee a b head0 head1 tail j k:ℕ):ℤ) := by
    exact_mod_cast (by simpa only [Nat.mul_assoc] using paid :
      numerator a b head0 head1 tail j k ≤ (b-a)*(rowHeight j*fee a b head0 head1 tail j k))
  exact le_of_mul_le_mul_left (quoted.trans cast) (by exact_mod_cast scale)

end OppermannP2.FiniteFeeChord.Zero800
