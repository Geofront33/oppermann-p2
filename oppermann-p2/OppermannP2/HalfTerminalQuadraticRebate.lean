import OppermannP2.HalfTerminalQuadraticPackedReadout

/-! Read the same terminal hard and marked word format at a configurable sieve trim. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate

open Finset LegendreP2 LegendreP2.FiniteSieve HalfJoint
open Greaves (score)
open Cutpoints (edge)
open Elementary (up)
open LegendreP2.Joint (linear linear_ge)
open private lt_edge from LegendreP2.JointWindow

set_option Elab.async false
set_option maxRecDepth 20000

def residual (trim s m : ℕ) : ℤ := 33537-(trim:ℤ)-s+2*trim*m

@[simp] theorem residual_legacy (s m : ℕ) : residual 472 s m=channelResidual s m := by
  unfold residual channelResidual
  ring

structure Sound (trim Q n A lo level : ℕ) (initial : Bool)
    (base P : Finset ℕ) (w : ℕ → ℝ) (words : TerminalWords) : Prop where
  hard : ∀ {d s}, TerminalCell lo (base∪P) d s →
    hardMass Q n A d (base∪P) ≤ words.hard.pos s ∧ -hardMass Q n A d (base∪P) ≤ words.hard.neg s
  marked : ∀ {d s m}, TerminalCell lo (base∪P) d s → m < 4 →
    (initial=true ∨ (m+1)*level ≤ s) → ∀ up,
    signed Q n A d (jointWeight n A base P w (residual trim s m)) up ≤ words.marks m s up

theorem sound_legacy {Q n A lo level : ℕ} {initial : Bool} {base P : Finset ℕ}
    {w : ℕ → ℝ} {words : TerminalWords} :
    Sound 472 Q n A lo level initial base P w words ↔ words.Sound Q n A lo level initial base P w := by
  constructor
  · intro h
    exact ⟨h.hard,fun c fit reached up => by simpa only [residual_legacy] using h.marked c fit reached up⟩
  · intro h
    exact ⟨h.hard,fun c fit reached up => by simpa only [residual_legacy] using h.marked c fit reached up⟩

def seed (trim : ℕ) (hard : Table) : TerminalWords :=
  ⟨hard,fun m s up => linear (if up then residual trim s m else -residual trim s m) (hard.pos s) (hard.neg s)⟩

theorem seed_sound {trim Q n A lo : ℕ} {base : Finset ℕ} (w : ℕ → ℝ) (hard : Table)
    (emptyBound : ∀ {d s}, TerminalCell lo base d s →
      hardMass Q n A d base ≤ hard.pos s ∧ -hardMass Q n A d base ≤ hard.neg s) :
    Sound trim Q n A lo 0 true base ∅ w (seed trim hard) := by
  refine ⟨fun c => by simpa [seed] using emptyBound (by simpa using c),?_⟩
  intro d s m cell _ _ up
  have ⟨pos,neg⟩ := emptyBound (d:=d) (s:=s) (by simpa using cell)
  rw [signed_eq_hard,signed_empty]
  cases up
  · simpa only [seed,sign,Bool.false_eq_true,ite_false,neg_one_mul,←neg_mul,Int.cast_neg] using
      linear_ge (c:=-(residual trim s m)) pos neg
  · simpa only [seed,sign,ite_true,one_mul] using linear_ge (c:=residual trim s m) pos neg

def roundedOffer (trim : ℕ) (words : TerminalWords) (lo hi k offset : ℕ) : ℕ :=
  up (rawOffer words (feeAddress lo k offset) (hi-lo+offset)).toNat (hi-trim)

theorem rawOffer_eq {trim lo hi k offset : ℕ} (words : TerminalWords)
    (order : lo ≤ hi) (fit : lo ≤ 33536) (trimFits : trim ≤ hi) :
    rawOffer words (feeAddress lo k offset) (hi-lo+offset) =
      words.marks 0 (feeAddress lo k offset) true +
        linear (((hi-trim:ℕ):ℤ)-k-residual trim (feeAddress lo k offset) 0)
          (words.hard.pos (feeAddress lo k offset)) (words.hard.neg (feeAddress lo k offset)) := by
  have geometry : ((hi-trim:ℕ):ℤ)-k-residual trim (feeAddress lo k offset) 0=((hi-lo+offset:ℕ):ℤ) := by
    unfold residual feeAddress
    push_cast [Nat.cast_sub fit,Nat.cast_sub trimFits,Nat.cast_sub order]
    ring
  rw [geometry,linear,ite_eq_left (Int.natCast_nonneg _)]
  rfl

theorem rounded_le_of_raw {trim lo hi k offset fee : ℕ} {words : TerminalWords}
    (room : trim < hi)
    (quoted : rawOffer words (feeAddress lo k offset) (hi-lo+offset) ≤ ((hi-trim)*fee:ℕ)) :
    roundedOffer trim words lo hi k offset ≤ fee := by
  unfold roundedOffer
  apply (ceilDiv_le_iff_le_mul (by omega : 0 < hi-trim)).mpr
  exact Int.toNat_le.mpr quoted

/-- A readable stage supplies a fee when two marked factors fit in the residual score budget. -/
theorem quote_of_readable_words_of_pair_room {trim n A lo hi level p offset fee : ℕ} {initial : Bool}
    {P : Finset ℕ} {w : ℕ → ℝ} {words : TerminalWords}
    (lower : 29504 ≤ lo) (order : lo ≤ hi) (fit : lo ≤ 33536) (trimCap : trim ≤ 512)
    (prime : p.Prime) (roughPrime : 5793 ≤ p) (last : (p:ℝ) < edge (hi-trim:ℕ))
    (before : level ≤ smallScore p) (pairRoom : 2*level ≤ hi+trim)
    (readable : feeAddress lo (smallScore p) offset ≤ terminalHigh)
    (marks : ∀ q ∈ P,q.Prime ∧ score q < (level:ℝ) ∧ score q-(2*trim:ℕ) ≤ w q)
    (state : Sound trim Grid.Q n A lo level initial ((5793:ℕ).primesBelow) P w words)
    (quoted : roundedOffer trim words lo hi (smallScore p) offset ≤ fee) :
    (p:ℝ)*((Grid.Q:ℝ)/width n)*localFee n A p 5793 (2*hi:ℕ) (hi-trim:ℕ)/(hi-trim:ℕ) ≤ fee := by
  let k := smallScore p
  let Y := hi-trim
  let s := feeAddress lo k offset
  have trimFits : trim ≤ hi := by omega
  have ypos : 0 < Y := by unfold Y; omega
  have liveScore : k < Y := (BuchstabTwoCut.score_lt_edge prime).mpr last
  have rebate : ((2*hi:ℕ):ℝ)-2*(Y:ℝ)=((2*trim:ℕ):ℝ) := by
    unfold Y
    push_cast [Nat.cast_sub trimFits]
    ring
  have rough : ((2*hi:ℕ):ℝ)-2*(Y:ℝ) ≤ score 5793 := by
    rw [rebate]
    have bound := Greaves.score_mono (x:=(2:ℝ)^8) (by positivity) (by norm_num : (2:ℝ)^8 ≤ 5793)
    rw [HalfGreaves.score_pow_two] at bound
    have cap : ((2*trim:ℕ):ℝ) ≤ 128*8 := by exact_mod_cast (show 2*trim ≤ 128*8 by omega)
    exact cap.trans bound
  have baseScore : edge k ≤ (p:ℝ) :=
    le_of_not_gt (mt (BuchstabTwoCut.score_lt_edge prime).mpr (lt_irrefl k))
  have scoreStart := (Joint.Packed.in_bucket_score (Joint.Packed.bucket_mem.mpr
    ⟨prime,baseScore,(BuchstabTwoCut.score_lt_edge prime).mp (Nat.lt_succ_self k)⟩)).1
  have pEdge : edge level ≤ (p:ℝ) :=
    le_of_not_gt (mt (BuchstabTwoCut.score_lt_edge prime).mpr (not_lt_of_ge before))
  have members (q : ℕ) (member : q ∈ P) :
      q.Prime ∧ q < p ∧ score q < (level:ℝ) ∧ score q-(((2*hi:ℕ):ℝ)-2*Y) ≤ w q := by
    obtain ⟨isPrime,small,weight⟩ := marks q member
    have earlier : (q:ℝ) < edge level := (lt_edge isPrime _).mp small
    exact ⟨isPrime,by exact_mod_cast earlier.trans_le pEdge,small,by rwa [rebate]⟩
  have places : k+1 ≤ s-(33536-lo) := by unfold s feeAddress; omega
  have cell : TerminalCell lo ((5793:ℕ).primesBelow∪P) p s := by
    refine ⟨prime.pos,readable,by unfold s feeAddress; omega,
      Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) places),?_⟩
    intro q inSets
    rcases mem_union.mp inSets with small | medium
    · obtain ⟨lt,qp⟩ := Nat.mem_primesBelow.mp small
      exact (Nat.coprime_primes prime qp).mpr (ne_of_gt (lt.trans_le roughPrime))
    · exact (Nat.coprime_primes prime (members q medium).1).mpr (ne_of_gt (members q medium).2.1)
  have ⟨pos,neg⟩ := state.hard cell
  have marked := state.marked (m:=0) cell (by decide) (Or.inr (by unfold s feeAddress; omega)) true
  have shift : (residual trim s 0:ℝ)+(((Y:ℤ)-k-residual trim s 0:ℤ):ℝ)=(Y:ℝ)-k := by
    push_cast
    ring
  have bound : signed Grid.Q n A p (jointWeight n A ((5793:ℕ).primesBelow) P w ((Y:ℝ)-k)) true ≤ rawOffer words s (hi-lo+offset) := by
    rw [←shift,rawOffer_eq words order fit trimFits]
    exact signed_translate_bound (increment:=(Y:ℤ)-k-residual trim s 0) marked pos neg
  have rounded : (rawOffer words s (hi-lo+offset):ℝ) ≤ (Y:ℝ)*fee := by
    have close : (rawOffer words s (hi-lo+offset)).toNat ≤ Y*fee :=
      (ceilDiv_le_iff_le_mul ypos).mp quoted
    have floor : (rawOffer words s (hi-lo+offset):ℝ) ≤ ((rawOffer words s (hi-lo+offset)).toNat:ℝ) :=
      by exact_mod_cast (show rawOffer words s (hi-lo+offset) ≤ ((rawOffer words s (hi-lo+offset)).toNat:ℤ) by omega)
    exact floor.trans (by exact_mod_cast close)
  have enough : (2*(level:ℝ)) ≤ ((2*hi:ℕ):ℝ)-Y := by
    apply le_sub_iff_add_le.mpr
    exact_mod_cast (show 2*level+Y ≤ 2*hi by unfold Y; omega)
  have base := fee_of_half_state (by decide : 0 < 5793) rough scoreStart
    (by exact_mod_cast liveScore.le) enough le_rfl members (bound.trans rounded)
  exact base.trans_eq (mul_div_cancel_left₀ (fee:ℝ) (by exact_mod_cast ypos.ne'))

/-- The original stage limit ensures the pair room throughout the bridge. -/
theorem quote_of_readable_words {trim n A lo hi level p offset fee : ℕ} {initial : Bool}
    {P : Finset ℕ} {w : ℕ → ℝ} {words : TerminalWords}
    (lower : 29504 ≤ lo) (order : lo ≤ hi) (fit : lo ≤ 33536) (trimCap : trim ≤ 512)
    (prime : p.Prime) (roughPrime : 5793 ≤ p) (last : (p:ℝ) < edge (hi-trim:ℕ))
    (before : level ≤ smallScore p) (markedLevel : level ≤ 8193)
    (readable : feeAddress lo (smallScore p) offset ≤ terminalHigh)
    (marks : ∀ q ∈ P,q.Prime ∧ score q < (level:ℝ) ∧ score q-(2*trim:ℕ) ≤ w q)
    (state : Sound trim Grid.Q n A lo level initial ((5793:ℕ).primesBelow) P w words)
    (quoted : roundedOffer trim words lo hi (smallScore p) offset ≤ fee) :
    (p:ℝ)*((Grid.Q:ℝ)/width n)*localFee n A p 5793 (2*hi:ℕ) (hi-trim:ℕ)/(hi-trim:ℕ) ≤ fee :=
  quote_of_readable_words_of_pair_room lower order fit trimCap prime roughPrime last before
    (by omega) readable marks state quoted

#print axioms seed_sound
#print axioms rawOffer_eq
#print axioms rounded_le_of_raw
#print axioms quote_of_readable_words_of_pair_room
#print axioms quote_of_readable_words

end OppermannP2.HalfTerminalQuadratic.Rebate
