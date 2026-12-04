import OppermannP2.HalfTerminalQuadraticPackedSuffixSound

/-! The actual sieve state can be maintained on the retained even addresses. -/

namespace OppermannP2.HalfTerminalQuadratic

open Finset LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.FiniteSieve.SimdWords (digit drop digit_drop)
open LegendreP2.Joint.Packed (Expr view)
open LegendreP2.Joint.Terminal.Machine (unitValue)

set_option Elab.async false
set_option maxRecDepth 16000

def PackedStage.readFrom (packed : PackedStage) (offset : ℕ) : TerminalWords :=
  ⟨⟨fun s => packed.read.hard.pos (s-2*offset),
      fun s => packed.read.hard.neg (s-2*offset)⟩,
    fun m s up => packed.read.marks m (s-2*offset) up⟩

def PackedStage.fillFrom (packed : PackedStage) (base : Table) (offset cap : ℕ) : TerminalWords :=
  selectedFill base (packed.readFrom offset) (fun s => 2*offset ≤ s ∧ 2 ∣ s) cap

theorem suffixPair_agrees {offset half : ℕ} {table : Table} {packed : Pair}
    (agrees : Simd.Agrees Simd.words (offset+half) (evenColumns table) packed) :
    Simd.Agrees Simd.words half (evenColumns (tableSuffix (2*offset) table)) (suffixPair offset packed) := by
  intro i fits
  have values := agrees (offset+i) (by omega)
  simpa only [evenColumns,tableSuffix,suffixPair,Simd.wordTable,Simd.words,digit_drop,Nat.mul_add] using values

theorem PackedStage.suffix_word (packed : PackedStage) (offset m : ℕ) (up : Bool) :
    (packed.suffix offset).word m up=drop (packed.word m up) offset := by
  match m with
  | 0 | 1 | 2 | m+3 => cases up <;> rfl

theorem PackedStage.suffix_sound_of_lattice {offset Q n A lower level cap : ℕ} {initial : Bool}
    {base P : Finset ℕ} {w : ℕ → ℝ} {packed : PackedStage} {baseWords : Table}
    (full : (latticeFill baseWords packed.read 2 cap).Sound Q n A lower level initial base P w)
    (weights : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ cap)
    (baseBound : ∀ {d s}, TerminalCell lower base d s → HalfJoint.hardMass Q n A d base≤baseWords.pos s) :
    ((packed.suffix offset).fillFrom baseWords offset cap).Sound Q n A lower level initial base P w := by
  refine full.transfer_selected ?_ weights baseBound
  intro s _ keep
  obtain ⟨start,lane,rfl⟩ := keep
  have even : 2 ∣ 2*lane := ⟨lane,rfl⟩
  have fullLane : 2*lane/2=lane := by omega
  have localLane : (2*lane-2*offset)/2=lane-offset := by omega
  have absolute : offset+(lane-offset)=lane := by omega
  constructor
  · simp only [latticeFill,ite_eq_left even,readFrom,read,suffix,suffixPair,fullLane,localLane,digit_drop,absolute,le_rfl]
  constructor
  · simp only [latticeFill,ite_eq_left even,readFrom,read,suffix,suffixPair,fullLane,localLane,digit_drop,absolute,le_rfl]
  · intro m _
    simp only [latticeFill,ite_eq_left even,readFrom,read,fullLane,localLane,suffix_word,view,digit_drop,absolute,le_rfl,
      and_self]

theorem PackedStage.AgreesFrom.covers {offset half level s : ℕ}
    {expected : TerminalWords} {after : PackedStage} (agrees : after.AgreesFrom offset half level expected)
    (top : terminalHigh=2*(offset+half)+1) (fits : s ≤ terminalHigh) (keep : 2*offset ≤ s ∧ 2 ∣ s) :
    CoversAt expected (after.readFrom offset) false level s := by
  obtain ⟨start,lane,rfl⟩ := keep
  have bound : lane-offset ≤ half := by omega
  have addr : 2*(offset+(lane-offset))=2*lane := by omega
  have localAddress : (2*lane-2*offset)/2=lane-offset := by omega
  obtain ⟨p,q⟩ := agrees.hard (lane-offset) bound
  have rebase : 2*offset+2*(lane-offset)=2*lane := by omega
  constructor
  · simpa only [evenColumns,tableSuffix,rebase,PackedStage.readFrom,PackedStage.read,localAddress,
      Simd.wordTable,Simd.words] using le_of_eq p
  constructor
  · simpa only [evenColumns,tableSuffix,rebase,PackedStage.readFrom,PackedStage.read,localAddress,
      Simd.wordTable,Simd.words] using le_of_eq q
  · intro m live
    have active := live.resolve_left (by decide : ¬false=true)
    have upper := agrees.marked m.val m.isLt (lane-offset) bound (by simpa only [addr] using active) true
    have lower := agrees.marked m.val m.isLt (lane-offset) bound (by simpa only [addr] using active) false
    rw [addr] at upper lower
    exact ⟨by simpa only [PackedStage.readFrom,PackedStage.read,localAddress] using le_of_eq upper.symm,
      by simpa only [PackedStage.readFrom,PackedStage.read,localAddress] using le_of_eq lower.symm⟩

theorem PackedStage.stepSuffixWith_sound {offset half coordinate n A lower level previousWeight : ℕ}
    {packedBase : Pair} {old after : PackedStage} {baseWords : Table} {g : Group} {initial : Bool}
    {base P B : Finset ℕ} {w : ℕ → ℝ} {transform : Expr → Expr}
    (scalar : ∀ {i}, i < half+1 → ∀ regs e, unitValue regs (half+1) i (transform e)=unitValue regs (half+1) i e)
    (top : terminalHigh=2*(offset+half)+1) (count : half+1 ≤ 34176) (parity : 2 ∣ g.score)
    (coordinates : ∀ i ≤ half, view coordinate i=i)
    (baseRead : Simd.Agrees Simd.words half (evenColumns (tableSuffix (2*offset) baseWords)) packedBase)
    (prior : (old.fillFrom baseWords offset previousWeight).Sound Grid.Q n A lower level initial base P w)
    (cert : Greaves.GroupCertificate Grid.Q terminalHigh B g 1)
    (disjoint : Disjoint (base∪P) B) (primes : ∀ p∈base∪P,p.Prime)
    (previous : level ≤ g.score) (rebate : 944 ≤ g.score)
    (complete : g.size*g.score ≤ terminalHigh → B.card=g.size)
    (weights : ∀ p∈P,0≤w p ∧ w p≤previousWeight) (previous_le : previousWeight≤g.score-944)
    (mark : ∀ p∈B,w p=(g.score-944:ℕ))
    (baseBound : ∀ {d s},TerminalCell lower base d s → HalfJoint.hardMass Grid.Q n A d base≤baseWords.pos s)
    (computed : stepSuffixWith transform offset half coordinate packedBase old g initial level previousWeight=some after) :
    (after.fillFrom baseWords offset (g.score-944)).Sound Grid.Q n A lower g.score false base (P∪B) w := by
  have hard : Simd.Agrees Simd.words half
      (evenColumns (tableSuffix (2*offset) (old.fillFrom baseWords offset previousWeight).hard)) old.hard := by
    intro i _
    have keep : 2*offset ≤ 2*offset+2*i ∧ 2 ∣ 2*offset+2*i := ⟨by omega,⟨offset+i,by omega⟩⟩
    have index : (2*offset+2*i-2*offset)/2=i := by omega
    simp only [evenColumns,tableSuffix,fillFrom,selectedFill,ite_eq_left keep,readFrom,read,index,
      Simd.wordTable,Simd.words,and_self]
  have marks : ∀ m < 4, ∀ i ≤ half, ∀ up, view (old.word m up) i=
      (old.fillFrom baseWords offset previousWeight).marks m (2*(offset+i)) up := by
    intro m _ i _ up
    have keep : 2*offset ≤ 2*(offset+i) ∧ 2 ∣ 2*(offset+i) := ⟨by omega,⟨offset+i,rfl⟩⟩
    have index : (2*(offset+i)-2*offset)/2=i := by omega
    simp only [fillFrom,selectedFill,ite_eq_left keep,readFrom,read,index]
  have updates := stepSuffixWith_agrees scalar top count parity rebate coordinates baseRead hard marks computed
  have physical := TerminalWords.compactAdvance_sound prior cert (by decide) disjoint primes previous rebate
    complete weights previous_le mark baseWords baseBound
  refine physical.transfer_selected (fun s fits keep => updates.covers top fits keep) ?_ baseBound
  intro p member
  rcases Finset.mem_union.mp member with oldPrime | freshPrime
  · exact ⟨(weights p oldPrime).1,(weights p oldPrime).2.trans (Nat.cast_le.mpr previous_le)⟩
  · rw [mark p freshPrime]
    exact ⟨Nat.cast_nonneg _,le_rfl⟩

theorem PackedStage.stepSuffix_sound {offset half coordinate n A lower level previousWeight : ℕ}
    {packedBase : Pair} {old after : PackedStage} {baseWords : Table} {g : Group} {initial : Bool}
    {base P B : Finset ℕ} {w : ℕ → ℝ}
    (top : terminalHigh=2*(offset+half)+1) (count : half+1 ≤ 34176) (parity : 2 ∣ g.score)
    (coordinates : ∀ i ≤ half, view coordinate i=i)
    (baseRead : Simd.Agrees Simd.words half (evenColumns (tableSuffix (2*offset) baseWords)) packedBase)
    (prior : (old.fillFrom baseWords offset previousWeight).Sound Grid.Q n A lower level initial base P w)
    (cert : Greaves.GroupCertificate Grid.Q terminalHigh B g 1)
    (disjoint : Disjoint (base∪P) B) (primes : ∀ p∈base∪P,p.Prime)
    (previous : level ≤ g.score) (rebate : 944 ≤ g.score)
    (complete : g.size*g.score ≤ terminalHigh → B.card=g.size)
    (weights : ∀ p∈P,0≤w p ∧ w p≤previousWeight) (previous_le : previousWeight≤g.score-944)
    (mark : ∀ p∈B,w p=(g.score-944:ℕ))
    (baseBound : ∀ {d s},TerminalCell lower base d s → HalfJoint.hardMass Grid.Q n A d base≤baseWords.pos s)
    (computed : stepSuffix offset half coordinate packedBase old g initial level previousWeight=some after) :
    (after.fillFrom baseWords offset (g.score-944)).Sound Grid.Q n A lower g.score false base (P∪B) w :=
  stepSuffixWith_sound (transform:=id) (fun _ _ _ => rfl) top count parity coordinates baseRead prior cert disjoint primes previous
    rebate complete weights previous_le mark baseBound computed

theorem PackedStage.stepSuffixPruned_sound {offset half coordinate n A lower level previousWeight : ℕ}
    {packedBase : Pair} {old after : PackedStage} {baseWords : Table} {g : Group} {initial : Bool}
    {base P B : Finset ℕ} {w : ℕ → ℝ}
    (top : terminalHigh=2*(offset+half)+1) (count : half+1 ≤ 34176) (parity : 2 ∣ g.score)
    (coordinates : ∀ i ≤ half, view coordinate i=i)
    (baseRead : Simd.Agrees Simd.words half (evenColumns (tableSuffix (2*offset) baseWords)) packedBase)
    (prior : (old.fillFrom baseWords offset previousWeight).Sound Grid.Q n A lower level initial base P w)
    (cert : Greaves.GroupCertificate Grid.Q terminalHigh B g 1)
    (disjoint : Disjoint (base∪P) B) (primes : ∀ p∈base∪P,p.Prime)
    (previous : level ≤ g.score) (rebate : 944 ≤ g.score)
    (complete : g.size*g.score ≤ terminalHigh → B.card=g.size)
    (weights : ∀ p∈P,0≤w p ∧ w p≤previousWeight) (previous_le : previousWeight≤g.score-944)
    (mark : ∀ p∈B,w p=(g.score-944:ℕ))
    (baseBound : ∀ {d s},TerminalCell lower base d s → HalfJoint.hardMass Grid.Q n A d base≤baseWords.pos s)
    (computed : stepSuffixPruned offset half coordinate packedBase old g initial level previousWeight=some after) :
    (after.fillFrom baseWords offset (g.score-944)).Sound Grid.Q n A lower g.score false base (P∪B) w :=
  stepSuffixWith_sound (transform:=prunePackedWindow (half+1)) prunePackedWindow_value top count parity coordinates baseRead prior cert disjoint primes previous
    rebate complete weights previous_le mark baseBound computed

#print axioms PackedStage.AgreesFrom.covers
#print axioms PackedStage.stepSuffix_sound
#print axioms PackedStage.stepSuffixPruned_sound
#print axioms PackedStage.suffix_sound_of_lattice

end OppermannP2.HalfTerminalQuadratic
