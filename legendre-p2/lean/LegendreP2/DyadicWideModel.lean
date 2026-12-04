module

public import LegendreP2.DyadicOuterPacketRange
public import LegendreP2.DyadicModelUnits
public import LegendreP2.DyadicRowMarks
public import LegendreP2.RosserModelSegments

@[expose] public section

namespace LegendreP2.Rosser.Groups.ModelBank.Generic
open VectorWords DyadicRosserSchedule DyadicBlockMachine.PriceWords

def words (p : Parameters) (seed : ℕ→Words) (c v : ℕ) : Words :=
  (segment p c 0 (seed c) v).getD ⟨0,0⟩

def mask (p : Parameters) (v j : ℕ) := decide (j<p.cutoff v)
def entry (p : Parameters) (seed : ℕ→Words) (c v : ℕ) := (words p seed c v).cell p.levels
def errorWord (p : Parameters) (seed : ℕ→Words) (z j : ℕ) := Elementary.up (entry p seed 0 z true j) 32
def profileWord (p : Parameters) (seed : ℕ→Words) (z s j : ℕ) := entry p seed (s-2) z true j

private theorem prior {p : Parameters} {seed : ℕ→Words} {c Z v : ℕ}
    (done_ : (segment p c 0 (seed c) Z).isSome=true) (le : v≤Z) :
    segment p c 0 (seed c) v=some (words p seed c v) := by
  rw [←Nat.add_sub_of_le le,segment_append] at done_
  cases e : segment p c 0 (seed c) v with
  | none=>simp [e] at done_
  | some w=>simp [words,e]

private theorem transition {p : Parameters} {seed : ℕ→Words} {c Z v : ℕ}
    (coeff : ∀i≤Z,p.packet i=widePacket i) (done_ : (segment p c 0 (seed c) Z).isSome=true)
    (lt : v<Z) :
    column (widePacket (v+1)) p.levels (v+1) (p.peak (v+1) c) (p.cutoff (v+1))
      (words p seed c v) (c==0)=some (words p seed c (v+1)) := by
  have h:=prior done_ (v:=v+1) (by omega)
  change ((segment p c 0 (seed c) v).bind (p.advance (0+v+1) c))=_ at h
  rw [prior done_ lt.le] at h
  simpa only [Parameters.advance,zero_add,Option.bind_some,coeff (v+1) lt] using h

/-- A successful integer replay at any model width and admissible cutoff
certifies the physical two-sided sieve at every earlier cutoff and level. -/
theorem tables (bt : DusartReduction.ButheTheta2) (theta : DyadicPrimeMass.Theta4) {Z z j : ℕ}
    (p : Parameters) (seed : ℕ→Words) (top : Z≤8192)
    (coeff : ∀v≤Z,p.packet v=widePacket v)
    (init : ∀s,3≤s→s≤15→∀b j,j<p.levels→profileSeed s j/32≤frac ((seed (s-2)).cell p.levels b j))
    (done_ : ∀c<14,(segment p c 0 (seed c) Z).isSome=true) (cut : z≤Z) (lev : j<p.levels) :
    TablesAtCut z (mask p) (errorWord p seed z) (profileWord p seed z) j := by
  have phys (v) (hv : v≤Z) := packet_and_skip_to_8192 bt theta (hv.trans top)
  constructor
  · apply le_trans _ (error_to_word _)
    apply model_induction_for (Z:=Z) widePacket (fun v hv=>(phys v hv).1) (fun v hv=>(phys v hv).2)
      (mask p) (entry p seed 0) _ z cut true j lev
    intro v hv b t ht
    have step:=transition coeff (done_ 0 (by decide)) hv
    rcases eq_or_ne ((widePacket (v+1)).ell 1) 0 with empty|active
    · have e:=column_skip empty step
      simp only [errorFloorFor,if_pos empty,entry,e,le_refl]
    · have h:=column_get (b:=b) (phys _ hv).1.base (by omega) active step ht (Or.inl rfl)
      simpa [errorFloorFor,active,mask,entry] using h
  · intro s l u
    apply profile_to_word
    apply profile_induction_for (Z:=Z) widePacket (fun v hv=>(phys v hv).1) (fun v hv=>(phys v hv).2)
      (mask p) (fun k=>profileSeed s k/32) (entry p seed (s-2))
      (fun b t ht=>init s l u b t ht) _ z cut true j lev (Or.inl rfl)
    intro v hv b t ht live
    have step:=transition coeff (done_ (s-2) (by omega)) hv
    rcases eq_or_ne ((widePacket (v+1)).ell 1) 0 with empty|active
    · have e:=column_skip empty step
      simp only [profileFloorFor,if_pos empty,entry,e,le_refl]
    · have h:=column_get (b:=b) (phys _ hv).1.base (by omega) active step ht (Or.inr live)
      simpa [profileFloorFor,active,mask,entry,show s-2≠0 by omega] using h

end LegendreP2.Rosser.Groups.ModelBank.Generic
