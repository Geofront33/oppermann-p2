import OppermannP2.HalfJointImplicitSound
import OppermannP2.HalfJointClampedReplay
import OppermannP2.HalfJointRow
import Batteries.Tactic.OpenPrivate

/-! Read a row of the score-eight reciprocal-mass family from a common
checked packed trace. Translated rows use the same hard and signed columns. -/

namespace OppermannP2.HalfJoint.ImplicitJoint.Band

open Finset LegendreP2 FiniteSieve Joint.Packed
open Cutpoints (edge)
open Greaves (score)
open Joint (linear)
open SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta mass_edge_of_theta)
open ImplicitGroups (MassEdgeBound)
open HalfGreaves (MarkPrefixBound mark_prefix_error)
open private edge_mono from OppermannP2.HalfJointImplicitLayout

set_option maxRecDepth 35000
set_option maxHeartbeats 2000000
set_option Elab.async false
set_option exponentiation.threshold 100000

attribute [local irreducible] roughWord

structure Row (G : Geometry) where
  hi : ℕ
  ordered : G.lo ≤ hi
  width : hi ≤ G.lo+64
  heightFits : 3192 ≤ hi

def Row.height {G : Geometry} (R : Row G) := R.hi-376

theorem Row.height_floor {G : Geometry} (R : Row G) : 2816 ≤ R.height := by
  have h := R.heightFits
  unfold height
  omega

private theorem Row.offset_real {G : Geometry} (R : Row G) :
    ((2*R.hi:ℕ):ℝ)-2*R.height=752 := by
  have h := R.heightFits
  unfold height
  rw [Nat.cast_sub (by omega : 376 ≤ R.hi)]
  push_cast
  ring

private theorem Row.offset_int {G : Geometry} (R : Row G) : (2:ℤ)*R.height-(2*R.hi:ℕ)=-752 := by
  have h := R.heightFits
  unfold height
  rw [Nat.cast_sub (by omega : 376 ≤ R.hi)]
  push_cast
  ring

def address (G : Geometry) (k : ℕ) : ℕ := G.offset+(k+4)/4

def raw {G : Geometry} (R : Row G) (s : State) (k : ℕ) : ℤ :=
  let x := address G k
  view s.up₀ x+linear ((R.height:ℤ)-k-Family.amount 0 x) (digit s.hard.a x) (-(digit s.hard.b x:ℤ))

def Quote {G : Geometry} (R : Row G) (states : ℕ→State) (cap : ℕ) (price : ℕ→ℕ)
    (i k : ℕ) : Prop :=
  i ≤ cap ∧ level i ≤ k ∧ 2*level i+R.height ≤ 2*R.hi ∧ raw R (states i) k ≤ (R.height:ℤ)*price k

private theorem tilt_nonnegative {G : Geometry} (R : Row G) (k : ℕ) :
    0 ≤ (R.height:ℤ)-k-Family.amount 0 (address G k) := by
  have address_ge : k+1 ≤ 4*((k+4)/4) := by omega
  have shift := G.offset_eq
  have limit := G.limit
  have ordered := R.ordered
  have h := R.heightFits
  unfold Family.amount Family.intercept Row.height address
  change 0 ≤ ((R.hi-376:ℕ):ℤ)-k-((29692:ℤ)-((4*(G.offset+(k+4)/4):ℕ):ℤ))
  rw [Nat.cast_sub (by omega : 376 ≤ R.hi),Nat.mul_add,shift]
  unfold Geometry.shift
  rw [Nat.cast_add,Nat.cast_sub limit]
  push_cast
  omega

private theorem raw_of_four {G : Geometry} (R : Row G) (s : State) (k : ℕ) :
    raw R s k ≤ raw R s (4*(k/4)) := by
  have addr : address G k=address G (4*(k/4)) := by unfold address; omega
  have order : 4*(k/4) ≤ k := Nat.mul_div_le _ _
  have atLeft := tilt_nonnegative R k
  have atRight := tilt_nonnegative R (4*(k/4))
  unfold raw
  dsimp only
  rw [addr] at atLeft ⊢
  simp only [linear,ite_eq_left atLeft,ite_eq_left atRight]
  refine add_le_add le_rfl ?_
  apply mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg _)
  exact sub_le_sub_right (sub_le_sub_left (by exact_mod_cast order) _) _

theorem quote_of_four {G : Geometry} {R : Row G} {states : ℕ→State} {cap i k : ℕ}
    {price : ℕ→ℕ} (prices : price (4*(k/4))=price k)
    (quote : Quote R states cap price i (4*(k/4))) : Quote R states cap price i k := by
  obtain ⟨stop,available,space,read⟩ := quote
  exact ⟨stop,available.trans (Nat.mul_div_le _ _),space,
    (raw_of_four R (states i) k).trans (by rwa [prices] at read)⟩

private theorem large_n {G : Geometry} (R : Row G) {n : ℕ} (row : InFiniteScore G.lo R.hi n) :
    511 ≤ n := by
  by_contra! small
  have ht := R.heightFits
  have hw := R.width
  have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
  have h : 1152 < G.lo := by omega
  have cmp : (512:ℕ)^128 < 2^G.lo := by
    rw [show (512:ℕ)^128=2^1152 from rfl]
    exact Nat.pow_lt_pow_right (by decide : 1<2) h
  exact cmp.not_ge (row.1.trans cap)

theorem fee_of_mass {G : Geometry} (R : Row G) (massBound : MassEdgeBound) {n left p cap : ℕ}
    {states : ℕ→State} {price : ℕ→ℕ} (row : InFiniteScore G.lo R.hi n)
    (init : Family.start roughWord=some (states 0))
    (steps : ∀ j < cap, Family.update roughWord (states j) (group j)=some (states (j+1)))
    (prime : p.Prime) (rough : 2^15 ≤ p) (last : (p:ℝ)<edge R.height)
    {i : ℕ} (quote : Quote R states cap price i (smallScore p)) :
    (p:ℝ)*((Grid.Q:ℝ)/width n)*localFee n left p (2^15) (2*R.hi:ℕ) R.height/R.height ≤
      price (smallScore p) := by
  let k := smallScore p
  let lane := (k+4)/4
  obtain ⟨index,lev,space,bound⟩ := quote
  have range : k<R.height := (BuchstabTwoCut.score_lt_edge prime).mpr last
  have large := large_n R row
  have live : 4*lane ≤ G.top := by
    have h := R.width
    unfold Geometry.top lane Row.height at *
    omega
  have placed : k+1 ≤ 4*lane := by unfold lane; omega
  have priorSteps : ∀ j < i, Family.update roughWord (states j) (group j)=some (states (j+1)) :=
    fun j hj=>steps j (hj.trans_le index)
  have hard : HardBounds Grid.Q n left G.top ((2^15:ℕ).primesBelow∪medium i) (hardAt G i) := by
    change HardBounds Grid.Q n left G.top (base∪medium i) (hardAt G i)
    rw [joined]
    exact hard_sound_of_mass G massBound large row left i
  have state := state_sound_of_mass G massBound large row left init priorSteps
  have below : edge k ≤ (p:ℝ) := le_of_not_gt (mt (BuchstabTwoCut.score_lt_edge prime).mpr (lt_irrefl k))
  have members (q : ℕ) (hq : q∈medium i) : q.Prime ∧ q<p ∧ score q < level i ∧
      score q-(((2*R.hi:ℕ):ℝ)-2*R.height) ≤ charge i q := by
    have inPrior : q∈prior i := Nat.mem_primesBelow.mpr (Family.in_band.mp hq).2
    have qp := (Nat.mem_primesBelow.mp inPrior).2
    have small := (known_of_mass massBound inPrior).trans_le ((edge_mono lev).trans below)
    refine ⟨qp,by exact_mod_cast small,actual_score_of_mass massBound inPrior,?_⟩
    rw [R.offset_real]
    exact charge_lower_of_mass massBound hq
  have read := hard_read G init priorSteps live
  have pos : (hardAt G i).pos (4*lane) = (digit (states i).hard.a (G.offset+lane):ℤ) := read.1
  have neg : (hardAt G i).neg (4*lane) = -(digit (states i).hard.b (G.offset+lane):ℤ) := read.2
  have equal : clampedRootFee R.height G.masterY (-752) (hardAt G i) (channels G (states i))
      (4*lane) k = raw R (states i) k := by
    unfold clampedRootFee channels raw
    rw [G.affine_amount,pos,neg,Nat.mul_div_cancel_left _ (by decide)]
    rfl
  have billed : clampedRootFee R.height G.masterY (-752) (hardAt G i) (channels G (states i))
      (4*lane) k ≤ (R.height:ℤ)*price k := equal.trans_le bound
  have roughFloor : ((2*R.hi:ℕ):ℝ)-2*R.height ≤ score ((2^15:ℕ):ℝ) := by
    rw [R.offset_real,show ((2^15:ℕ):ℝ) = (2:ℝ)^15 by norm_num,HalfGreaves.score_pow_two]
    norm_num
  have validState : ClampedBoundsOn (4∣·) Grid.Q n left G.top G.masterY
      ((2:ℤ)*R.height-(2*R.hi:ℕ)) ((2^15:ℕ).primesBelow) (medium i) (charge i) (level i)
      (channels G (states i)) := by rw [R.offset_int]; exact state
  have validRead : clampedRootFee R.height G.masterY ((2:ℤ)*R.height-(2*R.hi:ℕ))
      (hardAt G i) (channels G (states i)) (4*lane) k ≤ (R.height:ℤ)*price k := by
    rw [R.offset_int]
    exact billed
  exact fee_at_clamped_address_on (grid:=fun s=>4∣s) (Q:=Grid.Q) (n:=n) (left:=left)
    (z:=2^15) (Y:=R.height) (masterY:=G.masterY) (J:=2*R.hi) (top:=G.top) (level:=level i)
    (s:=4*lane) (f:=price k) (by decide) (by have h := R.height_floor; omega) prime rough last lev
    placed (dvd_mul_right _ _) live space roughFloor members hard validState validRead

theorem fee {G : Geometry} (R : Row G) (root : ThetaRoot) (tail : TailTheta) {n left p cap : ℕ}
    {states : ℕ→State} {price : ℕ→ℕ} (row : InFiniteScore G.lo R.hi n)
    (init : Family.start roughWord=some (states 0))
    (steps : ∀ j < cap, Family.update roughWord (states j) (group j)=some (states (j+1)))
    (prime : p.Prime) (rough : 2^15 ≤ p) (last : (p:ℝ)<edge R.height)
    {i : ℕ} (quote : Quote R states cap price i (smallScore p)) :
    (p:ℝ)*((Grid.Q:ℝ)/width n)*localFee n left p (2^15) (2*R.hi:ℕ) R.height/R.height ≤
      price (smallScore p) :=
  fee_of_mass R (mass_edge_of_theta root tail) row init steps prime rough last quote

theorem holdsAt_of_quotes_with_debit {G : Geometry} (R : Row G)
    (massBound : MassEdgeBound)
    {n cap roughCost marks : ℕ} {states : ℕ→State} {picked price : ℕ→ℕ}
    (row : InFiniteScore G.lo R.hi n)
    (init : Family.start roughWord=some (states 0))
    (steps : ∀ j < cap, Family.update roughWord (states j) (group j)=some (states (j+1)))
    (roughRead : digit roughWord.b G.offset=roughCost)
    (quotes : ∀ k, 1920 ≤ k → k<R.height → Quote R states cap price (picked k) k)
    (debit : ∀ a, (∀ p : ℕ, p.Prime → 2^15 ≤ p → (p:ℝ)<edge R.height →
      (p:ℝ)*((Grid.Q:ℝ)/width n)*localFee n a p (2^15) (2*R.hi:ℕ) R.height/R.height ≤
        price (smallScore p)) →
      (Grid.Q:ℝ)/width n*(∑ m ∈ SievePointwise.halfSupport n a ((2:ℝ)^15),
        HalfGreaves.peakWeight n a m*LegendreP2.Joint.marked (2*R.hi:ℕ) R.height m)/R.height ≤ marks)
    (margin : marks+squareWords G.lo R.hi 15 R.height Grid.Q<grossWord roughCost R.hi R.height) :
    HoldsAt n := by
  have large := large_n R row
  have height := R.height_floor
  have upper := R.width
  have hi := R.heightFits
  have reduced : R.height=R.hi-376 := rfl
  refine holdsAt_of_row_words (bits:=15) (Y:=R.height) (Q:=Grid.Q) (base:=roughCost) (marks:=marks)
    large (by omega) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) row ?_ ?_ margin
  · intro a _
    have hard := hard_seed_sound G large row a
    have realHard := HalfGreaves.Recurrence.base_readout (z:=((2^15:ℕ):ℝ)) (t:=hardSeed G)
      (by simpa only [Nat.ceil_natCast,mul_one] using hard)
    have read := (hard_seed_read G (k:=0) (by simp)).2
    rw [Nat.mul_zero,Nat.add_zero,roughRead] at read
    rw [read,Int.cast_neg,neg_neg] at realHard
    have castWord : ((Int.ofNat roughCost:ℤ):ℝ)=(roughCost:ℝ) := Int.cast_natCast _
    rw [castWord] at realHard
    simpa only [width,Nat.cast_pow,Nat.cast_ofNat] using realHard
  · intro a _
    have bounded (p : ℕ) (prime : p.Prime) (rough : 2^15 ≤ p) (last : (p:ℝ)<edge R.height) := by
      have low : 1920 ≤ smallScore p := by
        by_contra! lt
        have hp := (BuchstabTwoCut.score_lt_edge prime).mp lt
        have eq : edge (1920:ℕ)=(2:ℝ)^15 := by
          norm_num [edge,show (1920:ℝ)/128=(15:ℕ) by norm_num,Real.rpow_natCast]
        rw [eq] at hp
        exact hp.not_ge (by exact_mod_cast rough)
      exact fee_of_mass R massBound (left:=a) row init steps prime rough last
        (quotes (smallScore p) low ((BuchstabTwoCut.score_lt_edge prime).mpr last))
    exact debit a bounded

theorem holdsAt_of_quotes_of_mass {G : Geometry} (R : Row G)
    (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n cap roughCost marks : ℕ} {states : ℕ→State} {picked price : ℕ→ℕ}
    (row : InFiniteScore G.lo R.hi n)
    (init : Family.start roughWord=some (states 0))
    (steps : ∀ j < cap, Family.update roughWord (states j) (group j)=some (states (j+1)))
    (roughRead : digit roughWord.b G.offset=roughCost)
    (marksRead : markWord 15 R.height price=marks)
    (quotes : ∀ k, 1920 ≤ k → k<R.height → Quote R states cap price (picked k) k)
    (margin : marks+squareWords G.lo R.hi 15 R.height Grid.Q<grossWord roughCost R.hi R.height) :
    HoldsAt n := by
  apply holdsAt_of_quotes_with_debit R massBound (picked:=picked) row init steps roughRead quotes _ margin
  intro a bounded
  have inside (m : ℕ) (hm : m∈SievePointwise.halfSupport n a ((2^15:ℕ):ℝ)) : 0 < m :=
    (Nat.zero_le a).trans_lt (SievePointwise.mem_halfSupport.mp hm).1.1
  have used := marked_readout_of_prefix prefixError (bits:=15) (Y:=R.height) (J:=2*R.hi) (Q:=Grid.Q)
    (by decide) R.height_floor inside price bounded
  rw [marksRead] at used
  simpa only [width,Nat.cast_pow,Nat.cast_ofNat] using used

theorem holdsAt_of_quotes {G : Geometry} (R : Row G) (theta : Theta4) (root : ThetaRoot) (tail : TailTheta)
    {n cap roughCost marks : ℕ} {states : ℕ→State} {picked price : ℕ→ℕ}
    (row : InFiniteScore G.lo R.hi n)
    (init : Family.start roughWord=some (states 0))
    (steps : ∀ j < cap, Family.update roughWord (states j) (group j)=some (states (j+1)))
    (roughRead : digit roughWord.b G.offset=roughCost)
    (marksRead : markWord 15 R.height price=marks)
    (quotes : ∀ k, 1920 ≤ k → k<R.height → Quote R states cap price (picked k) k)
    (margin : marks+squareWords G.lo R.hi 15 R.height Grid.Q<grossWord roughCost R.hi R.height) :
    HoldsAt n :=
  holdsAt_of_quotes_of_mass R (mass_edge_of_theta root tail) (mark_prefix_error theta root)
    row init steps roughRead marksRead quotes margin

#print axioms holdsAt_of_quotes_with_debit
#print axioms holdsAt_of_quotes_of_mass

end OppermannP2.HalfJoint.ImplicitJoint.Band
