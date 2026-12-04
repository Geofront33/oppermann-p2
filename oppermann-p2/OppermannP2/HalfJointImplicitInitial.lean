import OppermannP2.HalfJointImplicitSeedWords
import OppermannP2.HalfJointClamped
import LegendreP2.JointFamilyStates

/-! Absolute addresses and all four signed channels at the start of the
score-eight reciprocal-mass sieve. -/

namespace OppermannP2.HalfJoint.ImplicitJoint

open Finset LegendreP2 FiniteSieve
open Greaves (slice strideTable)
open LegendreP2.Joint.Packed
open LegendreP2.Joint.Packed.Family (Shape)
open LegendreP2.Joint.Direct25 (Channels)
open LegendreP2.FiniteSieve.SimdWords (digit)

set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option Elab.async false

instance shape : Shape where
  extension := 3564
  intercept := 29688
  rebate := 752
  rebate_le := by decide
  grid_fits := by decide

structure Geometry where
  lo : ℕ
  interceptFits : 440 ≤ lo
  limit : lo ≤ 30128
  aligned : 4 ∣ lo

def Geometry.shift (G : Geometry) : ℕ := 30128-G.lo
def Geometry.offset (G : Geometry) : ℕ := G.shift/4
def Geometry.top (G : Geometry) : ℕ := G.lo+511
def Geometry.masterY (G : Geometry) : ℕ := 29688-G.shift

theorem Geometry.offset_eq (G : Geometry) : 4*G.offset=G.shift :=
  Nat.mul_div_cancel' (Nat.dvd_sub (by decide : 4 ∣ 30128) G.aligned)

theorem Geometry.absolute_room (G : Geometry) (k extra : ℕ) :
    4*(G.offset+k)+extra ≤ Family.stop ↔ 4*k+extra ≤ G.top := by
  have e := G.offset_eq
  have h := G.limit
  change _ ≤ 30639 ↔ _ ≤ _
  unfold Geometry.top Geometry.shift at *
  omega

theorem Geometry.count_live (G : Geometry) {k : ℕ} (live : 4*k ≤ G.top) :
    G.offset+k < Family.count := by
  have h := (G.absolute_room k 0).mpr (by simpa only [add_zero] using live)
  change _ ≤ 30639 at h
  change _ < 7660
  omega

theorem Geometry.affine_amount (G : Geometry) (m k : ℕ) :
    clampedAmount G.masterY (-752) m (4*k) = Family.amount m (G.offset+k) := by
  have h : G.shift ≤ 29688 := by
    have hm := G.interceptFits
    unfold Geometry.shift
    omega
  have address : ((4*(G.offset+k):ℕ):ℤ) = (G.shift:ℤ)+4*(k:ℤ) := by
    rw [Nat.mul_add,G.offset_eq]
    push_cast
    ring
  unfold clampedAmount Geometry.masterY Family.amount Family.intercept
  rw [Nat.cast_sub h,address]
  change _ = ((29688 + 4 + 752*m:ℕ):ℤ) - _
  push_cast
  ring

noncomputable def roughWord : Packed.Pair := Greaves.JointImplicitWheel.Hard5.output

open FiniteSieve.Simd (Agrees words)

theorem rough_word_agrees : Agrees words 7659 (strideTable 4 (ImplicitSeed.masterSeed 30000 15)) roughWord :=
  ImplicitSeed.packed_fifteen

attribute [local irreducible] roughWord

def hardSeed (G : Geometry) : Table := slice (ImplicitSeed.masterSeed 30000 15) G.shift

def channels (G : Geometry) (s : State) : Channels :=
  fun m k u => view (s.word m u) (G.offset+k/4)

theorem hard_seed_sound (G : Geometry) {n hi : ℕ} (large : 511 ≤ n)
    (row : InFiniteScore G.lo hi n) (left : ℕ) :
    HardBounds Grid.Q n left G.top ((2^15:ℕ).primesBelow) (hardSeed G) := by
  have hl := G.interceptFits
  exact ImplicitSeed.seed_sound large (by omega) G.limit row (by decide) (by decide) left

theorem shifted_read (G : Geometry) {t : Table} {word : Packed.Pair}
    (agreement : Agrees words 7659 (strideTable 4 t) word) {k : ℕ} (live : 4*k ≤ G.top) :
    (slice t G.shift).pos (4*k) = Int.ofNat (digit word.a (G.offset+k)) ∧
      (slice t G.shift).neg (4*k) = -(Int.ofNat (digit word.b (G.offset+k))) := by
  have fit : G.offset+k ≤ 7659 := by
    have h := G.count_live live
    change _ < 7660 at h
    omega
  have data := agreement (G.offset+k) fit
  have address : 4*(G.offset+k)=G.shift+4*k := by rw [Nat.mul_add,G.offset_eq]
  change t.pos (4*(G.offset+k)) = _ ∧ t.neg (4*(G.offset+k)) = _ at data
  change t.pos (G.shift+4*k) = _ ∧ t.neg (G.shift+4*k) = _
  exact ⟨(congrArg t.pos address.symm).trans data.1,(congrArg t.neg address.symm).trans data.2⟩

theorem hard_seed_read (G : Geometry) {k : ℕ} (live : 4*k ≤ G.top) :
    (hardSeed G).pos (4*k) = Int.ofNat (digit roughWord.a (G.offset+k)) ∧
      (hardSeed G).neg (4*k) = -(Int.ofNat (digit roughWord.b (G.offset+k))) :=
  shifted_read G rough_word_agrees live

attribute [local irreducible] hardSeed

theorem start_cells {s : State} {b : Packed.Pair} (h : Family.start b=some s)
    (m : ℕ) (hm : m≤1) (u : Bool) (x : ℕ) (hx : x<Family.count) :
    view (s.word m u) x=Joint.linear (if u then Family.amount m x else -Family.amount m x)
      (digit b.a x) (-(digit b.b x:ℤ)) := by
  simp only [Family.start,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at h
  obtain ⟨p,hp,n,hn,r,hr,t,ht,rfl⟩ := h
  have get (m : ℕ) (u : Bool) (w : ℕ)
      (f : (Expr.hard (if u then Family.residual m else .sub (.num 0) (Family.residual m))
        0 1 0).run Family.count Family.coords (startRegs b)=some w) :
      view w x=Joint.linear (if u then Family.amount m x else -Family.amount m x)
        (digit b.a x) (-(digit b.b x:ℤ)) := by
    rw [Expr.run_get _ _ hx (Family.coords_get hx) f]
    cases u <;> simp [Expr.scalar,Family.residual,constant,Family.amount,startRegs]
  interval_cases m <;> cases u
  · exact get _ _ _ hn
  · exact get _ _ _ hp
  · exact get _ _ _ ht
  · exact get _ _ _ hr

theorem signed_seed_sound (G : Geometry) {n hi : ℕ} (large : 511 ≤ n)
    (row : InFiniteScore G.lo hi n) (left : ℕ) {start : State}
    (started : Family.start roughWord = some start) (w : ℕ → ℝ) :
    ClampedBoundsOn (4 ∣ ·) Grid.Q n left G.top G.masterY (-752) ((2^15:ℕ).primesBelow)
      ∅ w 1920 (channels G start) := by
  have initial := clamped_start (Y:=G.masterY) (-752) ((2^15:ℕ).primesBelow) w 1920
    (hard_seed_sound G large row left)
  intro d s m grid positive live fits anchor power cop u
  obtain ⟨k,rfl⟩ := grid
  have read := hard_seed_read G live
  have posRead : (hardSeed G).pos (4*k) = (digit roughWord.a (G.offset+k):ℤ) := read.1
  have negRead : (hardSeed G).neg (4*k) = -(digit roughWord.b (G.offset+k):ℤ) := read.2
  have stored : channels G start m (4*k) u = view (start.word m u) (G.offset+k) := by
    unfold channels
    rw [Nat.mul_div_cancel_left _ (by decide)]
  have exactCell : channels G start m (4*k) u =
      Joint.linear (if u then clampedAmount G.masterY (-752) m (4*k) else
        -clampedAmount G.masterY (-752) m (4*k)) ((hardSeed G).pos (4*k)) ((hardSeed G).neg (4*k)) := by
    rw [stored,start_cells started m fits u (G.offset+k) (G.count_live live),
      ← posRead,← negRead,← G.affine_amount]
  rw [exactCell]
  exact initial d (4*k) m positive live fits anchor power cop u

#print axioms signed_seed_sound

end OppermannP2.HalfJoint.ImplicitJoint
