module

public import LegendreP2.JointBank26Groups
public import LegendreP2.JointStreamGeometry

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
open FiniteSieve FiniteTriangle Greaves MarkBuckets Cutpoints

def level (i : ℕ) : ℕ :=
  if i≤320 then 2048+4*i else 3328+64*(i-320)

def group (i : ℕ) : Group :=
  if i<192 then (First.cell (level i) (level (i+1))).group
  else if i<320 then PrimeSegments.group (i-192)
  else Analytic.group Grid.Q stop (level i) (level (i+1))

theorem label (i : ℕ) : (group i).score=level (i+1) := by
  unfold group
  split_ifs with early mid
  · rfl
  · change 2816+4*((i-192)+1)=level (i+1)
    unfold level;split_ifs <;> omega
  · rfl

theorem growing (i : ℕ) : level i≤level (i+1) := by unfold level;split_ifs <;> omega
theorem aligned (i : ℕ) : 4∣level i := by unfold level;split_ifs <;> omega
theorem gated (i : ℕ) : Stream.gate (fun j=>level (j+1)) i=level i := by cases i <;> rfl

theorem certificate {C : ℝ} (hd : Dusart56 C) (i : ℕ) :
    GroupCertificate Grid.Q stop (bucket (level i) (level (i+1))) (group i) 1 := by
  unfold group
  split_ifs with early mid
  · apply First.cell_certificate <;> unfold level <;> split_ifs <;> omega
  · have eq1 : PrimeSegments.scoreAt (i-192)=level i := by unfold PrimeSegments.scoreAt level;split_ifs <;> omega
    have eq2 : PrimeSegments.scoreAt (i-192+1)=level (i+1) := by unfold PrimeSegments.scoreAt level;split_ifs <;> omega
    simpa only [eq1,eq2] using PrimeSegments.group_certificate (i-192) (by omega) stop
  · exact Analytic.certificate hd (by decide) (by unfold level;split_ifs <;> omega) (growing i)

instance layout : Stream.Layout where
  last i:=level (i+1)
  descriptor:=group
  grow i:=by rw [gated];exact growing i
  aligned i:=aligned (i+1)
  label:=label
  certificate hd i:=by rw [gated];exact certificate hd i

theorem stream_level (i : ℕ) : Stream.level i=level i := gated i

end LegendreP2.Joint.Packed.Refined
