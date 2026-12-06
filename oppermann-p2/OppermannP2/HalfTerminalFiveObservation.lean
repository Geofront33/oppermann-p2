import OppermannP2.HalfTerminalFivePackedPrefix
import OppermannP2.HalfTerminalFiveStateQuote

/-! Check the marked debit offers at all requested addresses of a packed stage. -/

namespace OppermannP2.HalfTerminalFive

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.FiniteSieve.SimdWords
open LegendreP2.Joint (linear)
open LegendreP2.Joint.Packed (Expr view minimum_get)
open LegendreP2.Joint.Terminal.Machine (coords coords_get cachedExpr cachedExpr_eq fastShared_get unitValue)
open LegendreP2.Elementary (up)
open HalfTerminalQuadratic (terminalHigh)
open Program (count)

set_option maxRecDepth 10000
set_option Elab.async false

def shiftedOffer (span : ℕ) : Expr :=
  .add (.get 6 0) (.hard (.num span) 4 5 0)

noncomputable def offerRegisters (state : PackedState) : ℕ → ℕ :=
  registers coords state.hard state.hard state.hard state.center ⟨0,0⟩ 0 0 0 0

noncomputable def checkLimit (state : PackedState) (span limit : ℕ) : Option Bool := do
  let prices ← cachedExpr (Simd.Cache.make count) (offerRegisters state) (shiftedOffer span)
  let cheapest ← guardedMin count prices limit
  return prices == cheapest

theorem checkLimit_sound {state : PackedState} {span limit s : ℕ} (fit : s ≤ terminalHigh)
    (checked : checkLimit state span limit=some true) :
    state.read.center true s+(span:ℤ)*state.read.hard.pos s ≤ view limit s := by
  simp only [checkLimit,cachedExpr_eq,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,
    beq_iff_eq] at checked
  obtain ⟨prices,priced,cheapest,comparison,rfl⟩ := checked
  have live : s<count := fit.trans_lt (by decide)
  have scalars := fastShared_get (offerRegisters state) (shiftedOffer span) (by decide) live
    (coords_get live) priced
  have minimum := minimum_get comparison live
  have inequality : view prices s ≤ view limit s := by omega
  rw [scalars] at inequality
  simpa only [shiftedOffer,unitValue,Nat.add_zero,ite_eq_left live,offerRegisters,registers,
    linear,ite_eq_left (Int.natCast_nonneg _),PackedState.read,Simd.wordTable,Simd.words,view,ite_true] using inequality

structure Limits where
  narrow : ℕ
  wide : ℕ

def Limits.read (limit : Limits) (span address : ℕ) : ℤ :=
  view (if span=4 then limit.narrow else limit.wide) address

noncomputable def Limits.check (limit : Limits) (state : PackedState) : Bool :=
  checkLimit state 4 limit.narrow == some true && checkLimit state 16 limit.wide == some true

theorem Limits.sound {limit : Limits} {state : PackedState} {span s : ℕ}
    (fit : s ≤ terminalHigh) (size : span=4 ∨ span=16) (checked : limit.check state=true) :
    state.read.center true s+(span:ℤ)*state.read.hard.pos s ≤ limit.read span s := by
  have ⟨narrow,wide⟩ : checkLimit state 4 limit.narrow=some true ∧
      checkLimit state 16 limit.wide=some true := by
    simpa only [Limits.check,Bool.and_eq_true_iff,beq_iff_eq] using checked
  rcases size with rfl|rfl
  · exact checkLimit_sound fit narrow
  · exact checkLimit_sound fit wide

theorem State.fee_bounded {state : State} {lo hi k fee : ℕ} (live : 416<hi)
    (hard : 0 ≤ state.hard.pos (referenceAddress lo k))
    (offer : state.center true (referenceAddress lo k)+
      ((hi-lo:ℕ):ℤ)*state.hard.pos (referenceAddress lo k) ≤ ((fee*(hi-416):ℕ):ℤ)) :
    state.fee lo hi k ≤ fee := by
  unfold State.fee roundedFee
  dsimp only
  have hardCast := Int.toNat_of_nonneg hard
  rw [hardCast]
  have h : (state.center true (referenceAddress lo k)+
      ((hi-lo:ℕ):ℤ)*state.hard.pos (referenceAddress lo k)).toNat ≤ fee*(hi-416) := by omega
  exact (ceilDiv_le_iff_le_mul (by omega : 0<hi-416)).mpr (by simpa only [Nat.mul_comm] using h)

theorem observed_fee_bounded {state : PackedState} {lo hi k fee : ℕ} {limit : Limits}
    (rowLive : 416<hi) (fit : referenceAddress lo k ≤ terminalHigh) (size : hi-lo=4 ∨ hi-lo=16)
    (checked : limit.check state=true)
    (claim : limit.read (hi-lo) (referenceAddress lo k) ≤ ((fee*(hi-416):ℕ):ℤ)) :
    state.read.fee lo hi k ≤ fee := by
  exact State.fee_bounded rowLive (Int.natCast_nonneg _) ((limit.sound fit size checked).trans claim)

theorem actual_quote_of_offer {n A lo hi i p fee : ℕ} {pack : PackedState}
    (order : lo ≤ hi) (height : 416 < hi) (last : hi ≤ 33536)
    (prime : p.Prime) (cut : 8192 ≤ p)
    (atMost : (p:ℝ)<Cutpoints.edge (hi-416:ℕ))
    (eligible : stageLevel i ≤ smallScore p)
    (room : 2*stageLevel i+(hi-416) ≤ 2*hi)
    (inRange : referenceAddress lo (smallScore p) ≤ terminalHigh)
    (valid : (physicalPrefix i pack).Sound n A lo)
    (claim : pack.read.center true (referenceAddress lo (smallScore p)) +
      ((hi-lo:ℕ):ℤ)*pack.read.hard.pos (referenceAddress lo (smallScore p)) ≤ ((fee*(hi-416):ℕ):ℤ)) :
    (p:ℝ)*((Grid.Q:ℝ)/HalfJoint.«width» n)*HalfJoint.localFee n A p 8192 (2*hi:ℕ)
      (hi-416:ℕ)/(hi-416:ℕ) ≤ fee := by
  let k := smallScore p
  have base : Cutpoints.edge k ≤ (p:ℝ) :=
    le_of_not_gt (mt (BuchstabTwoCut.score_lt_edge prime).mpr (lt_irrefl k))
  have scoreLower := (LegendreP2.Joint.Packed.in_bucket_score
    (LegendreP2.Joint.Packed.bucket_mem.mpr
      ⟨prime,base,(BuchstabTwoCut.score_lt_edge prime).mp (Nat.lt_succ_self k)⟩)).1
  have large : stageLevel i ≤ referenceAddress lo k := by unfold referenceAddress; omega
  have earlier (q : ℕ) (hq : q ∈ selected i) :
      q.Prime ∧ q<p ∧ Greaves.score q < stageLevel i ∧ Greaves.score q-832 ≤ prices i q := by
    obtain ⟨qp,past,weight,_,_⟩ := valid.prices q hq
    have lower : (stageLevel i:ℝ) ≤ k := by exact_mod_cast eligible
    have qscore := lt_of_lt_of_le past (lower.trans scoreLower)
    have qp' : q<p := by
      by_contra! wrong
      exact qscore.not_ge (Greaves.score_mono (Nat.cast_pos.mpr prime.pos) (by exact_mod_cast wrong))
    exact ⟨qp,qp',past,weight⟩
  have actual := State.fee_sound_at_anchor valid.physical order height last prime cut atMost
    inRange large room earlier
  exact actual.trans (by exact_mod_cast State.fee_bounded height (Int.natCast_nonneg _) claim)

theorem actual_quote_of_observed {n A lo hi i p fee : ℕ} {pack : PackedState} {limit : Limits}
    (start : 25984 ≤ lo) (order : lo ≤ hi) (last : hi ≤ 29504)
    (span : hi-lo=4 ∨ hi-lo=16) (prime : p.Prime) (cut : 8192 ≤ p)
    (atMost : (p:ℝ)<Cutpoints.edge (hi-416:ℕ))
    (eligible : stageLevel i ≤ smallScore p)
    (room : 2*stageLevel i+(hi-416) ≤ 2*hi)
    (valid : (physicalPrefix i pack).Sound n A lo) (observed : limit.check pack=true)
    (claim : limit.read (hi-lo) (referenceAddress lo (smallScore p)) ≤ ((fee*(hi-416):ℕ):ℤ)) :
    (p:ℝ)*((Grid.Q:ℝ)/HalfJoint.«width» n)*HalfJoint.localFee n A p 8192 (2*hi:ℕ)
      (hi-416:ℕ)/(hi-416:ℕ) ≤ fee := by
  have before : smallScore p<hi-416 := (BuchstabTwoCut.score_lt_edge prime).mpr atMost
  have inRange : referenceAddress lo (smallScore p) ≤ terminalHigh := by
    unfold referenceAddress HalfTerminalQuadratic.terminalHigh
    rcases span with w|w <;> omega
  exact actual_quote_of_offer order (by omega) (last.trans (by decide)) prime cut atMost
    eligible room inRange valid ((limit.sound inRange span observed).trans claim)

#print axioms checkLimit_sound
#print axioms observed_fee_bounded
#print axioms actual_quote_of_observed
#print axioms actual_quote_of_offer

end OppermannP2.HalfTerminalFive
