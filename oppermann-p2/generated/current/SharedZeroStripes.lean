import ChordWords
import SharedZeroReadout
import ExtendedPackedRun

/-! A head score uses one stage across all rows. Over a chord, its
physical addresses are a stride-32 stripe with constant marked drift. -/

namespace OppermannP2.FiniteFeeChord.Zero800

open LegendreP2 FiniteSieve SimdWords Simd.Cache
open LegendreP2.Joint.Packed (view plainMul plainMul_get)
open HalfTerminalQuadratic.Rebased (round32)
open OppermannP2.CoupledLattice.Packed
open OppermannP2.CoupledLattice.Packed.Extended (State)

def lastLattice : ℕ := 1615

private def hardStripe (length s word : ℕ) : ℕ :=
  laneSlice (gather 32 8 (laneSlice word s (32*length))) 0 length

private theorem hardStripe_digit {length s word i : ℕ} (live : i<length) (capacity : length≤256) :
    digit (hardStripe length s word) i=digit word (s+32*i) := by
  simp only [hardStripe, laneSlice_digit live, Nat.zero_add]
  rw [gather_digit (by decide : 0<32) (by omega : i<2^8)]
  exact laneSlice_digit (by omega)

private def markedStripe (length s : ℕ) (state : State) : Option ℕ := do
  let hard := hardStripe length s state.hard.a
  let marked := laneSlice state.mark.up ((s+31)/32) length
  let correction ← plainMul length hard (32+(nextLattice s-s))
  (make length).add marked correction

private theorem markedStripe_at {length s i word t : ℕ} {state : State}
    (live : i<length) (capacity : length≤256) (started : t≠0)
    (inside : s+32*i+31≤reference+511) (verified : markedStripe length s state=some word) :
    view word i=addressOffer (state.frame lastLattice) t (s+32*i) := by
  simp only [markedStripe,bind,Option.bind_eq_some_iff] at verified
  obtain ⟨correction,product,combined⟩ := verified
  have addition := unsigned_add_view (i:=i) combined
  rw [plainMul_get product,hardStripe_digit live capacity] at addition
  have markRead : view (laneSlice state.mark.up ((s+31)/32) length) i =
      view state.mark.up ((s+31)/32+i) := by
    unfold view
    rw [laneSlice_digit live]
  rw [markRead] at addition
  have horiz : nextLattice (s+32*i) ≤ reference+511 := by
    unfold nextLattice
    omega
  have round : round32 reference (s+32*i)=nextLattice (s+32*i) := by
    unfold round32 nextLattice
    exact min_eq_right horiz
  have index : latticeIndex lastLattice (nextLattice (s+32*i))=(s+31)/32+i := by
    unfold latticeIndex lastLattice nextLattice reference at *
    omega
  have drift : nextLattice (s+32*i)-(s+32*i)=nextLattice s-s := by
    unfold nextLattice
    omega
  simp only [addressOffer,ite_eq_right started,State.frame,Extended.frameOf,denseTable,round,index,drift]
  simpa only [Nat.cast_mul,mul_comm] using addition

private theorem address_translate_back {j b k : ℕ} (order : j ≤ b) (live : b ≤ maxRow) :
    physical b k+32*(b-j)=physical j k := by
  simp only [physical,shiftedAddress,reference,rowLo,maxRow] at *
  omega

/-- The first score may use the unmarked seed. Every positive stage uses
one packed comparison of its whole stripe, without a competing seed quote. -/
def checkHeadStripe (a b k t first last : ℕ) (state : State) : Option Bool :=
  let d := b-a
  let length := d+1
  let s := physical b k
  if t=0 then
    let hard := hardStripe length s state.hard.a
    some ((List.range length).all fun i =>
      decide ((d:ℤ)*((reference:ℤ)+34-((s+32*i:ℕ):ℤ))*digit hard i ≤ (i*first+(d-i)*last:ℕ)))
  else do
    let offered ← markedStripe length s state
    checkChord d first last offered

theorem checkHeadStripe_at {a b k t first last j : ℕ} {state : State}
    (left : a ≤ j) (right : j ≤ b) (chordScope : b ≤ maxRow) (capacity : b-a<256)
    (score : k<rowHeight j) (verified : checkHeadStripe a b k t first last state=some true) :
    ((b-a:ℕ):ℤ)*addressOffer (state.frame lastLattice) t (physical j k) ≤
      (((b-j)*first+(j-a)*last:ℕ):ℤ) := by
  let i := b-j
  have live : i<b-a+1 := by omega
  have size : b-a+1≤256 := by omega
  have lastWeight : b-a-i=j-a := by omega
  have address : physical b k+32*i=physical j k := address_translate_back right chordScope
  by_cases seed : t=0
  · simp only [checkHeadStripe, ite_eq_left seed, Option.some.injEq] at verified
    have checked := of_decide_eq_true (List.all_eq_true.mp verified i (List.mem_range.mpr live))
    rw [hardStripe_digit live size,address,lastWeight] at checked
    simpa only [addressOffer,seed,ite_true,State.frame,Extended.frameOf,denseTable,i,mul_assoc] using checked
  · simp only [checkHeadStripe,ite_eq_right seed,bind,Option.bind_eq_some_iff] at verified
    obtain ⟨word,read,ordered⟩ := verified
    have inside := physical_live (right.trans chordScope) score
    rw [←address] at inside
    have compared := checkChord_at capacity (Nat.le_of_lt_succ live) ordered
    rw [markedStripe_at live size seed inside read,address,lastWeight] at compared
    exact compared

#print axioms checkHeadStripe_at

end OppermannP2.FiniteFeeChord.Zero800
