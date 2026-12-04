import LegendreP2.DyadicWideModel
import LegendreP2.DyadicModelSeed
import OppermannP2.Analytic.TailA8NoPsiPackets

/-! The ordinary Rosser support profile with the repriced quarter packets. -/

namespace OppermannP2.D9CoarseProfile

open LegendreP2 LegendreP2.Rosser LegendreP2.Rosser.Groups
open ModelBank ModelBank.Generic VectorWords DyadicRosserSchedule DyadicBlockMachine.PriceWords
open FiniteSieve.SimdWords

set_option maxRecDepth 6000

private theorem prior {p : ModelBank.Parameters} {seed : ℕ → Words} {c Z v : ℕ}
    (done_ : (segment p c 0 (seed c) Z).isSome = true) (le : v ≤ Z) :
    segment p c 0 (seed c) v = some (words p seed c v) := by
  rw [← Nat.add_sub_of_le le, segment_append] at done_
  cases e : segment p c 0 (seed c) v with
  | none => simp [e] at done_
  | some w => simp [words, e]

private theorem transition {p : ModelBank.Parameters} {seed : ℕ → Words} {c Z v : ℕ}
    (done_ : (segment p c 0 (seed c) Z).isSome = true) (lt : v < Z) :
    column (p.packet (v+1)) p.levels (v+1) (p.peak (v+1) c) (p.cutoff (v+1))
      (words p seed c v) (c == 0) = some (words p seed c (v+1)) := by
  have h := prior done_ (v := v+1) (by omega)
  change ((segment p c 0 (seed c) v).bind (p.advance (0+v+1) c)) = _ at h
  rw [prior done_ lt.le] at h
  simpa only [ModelBank.Parameters.advance, zero_add, Option.bind_some] using h

/-- Physical estimates for the packets suffice to verify a profile channel. -/
theorem support_of_packet_channel {Z z j s : ℕ} (p : ModelBank.Parameters) (seed : ℕ → Words)
    (phys : ∀ v ≤ Z, (p.packet v).Sound (bucket v) ∧ ((p.packet v).ell 1=0 ↔ primes v=[]))
    (left : 3 ≤ s)
    (init : ∀ b i, i < p.levels → profileSeed s i/32 ≤ frac ((seed (s-2)).cell p.levels b i))
    (done_ : (segment p (s-2) 0 (seed (s-2)) Z).isSome = true)
    (cut : z ≤ Z) (lev : j < p.levels) :
    support CompletePrimes.score (profileSeed s) (schedule (Generic.mask p) z) true j ≤
      val (profileWord p seed z s j) := by
  apply profile_to_word
  apply profile_induction_for (Z := Z) p.packet (fun v hv => (phys v hv).1)
    (fun v hv => (phys v hv).2) (Generic.mask p) (fun k => profileSeed s k/32)
    (entry p seed (s-2)) init _ z cut true j lev (Or.inl rfl)
  intro v hv b t ht live
  have step := transition done_ hv
  rcases eq_or_ne ((p.packet (v+1)).ell 1) 0 with empty | active
  · have e := column_skip empty step
    simp only [profileFloorFor, ite_eq_left empty, entry, e, le_refl]
  · have h := column_get (b := b) (phys _ (Nat.succ_le_of_lt hv)).1.base
      (by omega) active step ht (Or.inr live)
    simpa [profileFloorFor, active, Generic.mask, entry, show s-2 ≠ 0 by omega] using h

/-- Replaying a single profile channel suffices to certify its physical support bounds. -/
theorem support_of_channel (rh : RiemannHypothesis) (theta : DyadicPrimeMass.Theta4)
    {Z z j s : ℕ} (p : ModelBank.Parameters) (seed : ℕ → Words) (top : Z ≤ 8192)
    (coeff : ∀ v ≤ Z, p.packet v = TailA8Repriced.NoFinitePsi.hybridPacket v)
    (left : 3 ≤ s)
    (init : ∀ b i, i < p.levels → profileSeed s i/32 ≤ frac ((seed (s-2)).cell p.levels b i))
    (done_ : (segment p (s-2) 0 (seed (s-2)) Z).isSome = true)
    (cut : z ≤ Z) (lev : j < p.levels) :
    support CompletePrimes.score (profileSeed s) (schedule (Generic.mask p) z) true j ≤
      val (profileWord p seed z s j) :=
  support_of_packet_channel p seed (fun v hv => by
    rw [coeff v hv]
    exact TailA8Repriced.NoFinitePsi.packet_and_skip rh theta (hv.trans top)) left init done_ cut lev

def parameters (levels : ℕ) (peak : ℕ → ℕ → ℕ) : ModelBank.Parameters where
  levels := levels
  packet := TailA8Repriced.NoFinitePsi.hybridPacket
  peak := peak
  cutoff := fun _ => 0

theorem ordinary_mask (levels : ℕ) (peak : ℕ → ℕ → ℕ) :
    Generic.mask (parameters levels peak) = ScoredSieve.noClip := by
  funext v j
  simp [Generic.mask, parameters]

def initial (levels c : ℕ) : Words :=
  let w := ModelBank.seed c
  let shift := FiniteSieve.SimdWords.width*(levels-ModelBank.length)
  ⟨w.lower <<< shift, w.upper <<< shift⟩

theorem append_checked {p : ModelBank.Parameters} {c a b : ℕ} {seed middle last : Words}
    (first : segment p c 0 seed a = some middle)
    (second : segment p c a middle b = some last) :
    segment p c 0 seed (a+b) = some last := by
  rw [segment_append, first]
  simpa only [Option.bind_some, Nat.zero_add] using second

private theorem seed_column {levels s j : ℕ} (wide : ModelBank.length ≤ levels) (left : 3 ≤ s)
    (right : s ≤ 15) (b : Bool) : profileSeed s j/32 ≤ frac ((initial levels (s-2)).cell levels b j) := by
  by_cases old : j < ModelBank.length
  · have idx : rev levels j = rev ModelBank.length j+(levels-ModelBank.length) := by
      unfold rev
      omega
    have move (x : ℕ) :
        digit (x <<< (FiniteSieve.SimdWords.width*(levels-ModelBank.length))) (rev levels j) =
          digit x (rev ModelBank.length j) := by
      rw [idx,digit_div,digit_div,Nat.shiftLeft_eq,pow_mul,pow_add]
      exact congrArg (·%radix) (Nat.mul_div_mul_right x (radix^_) (Nat.pow_pos (by decide : 0<radix)))
    have cell : (initial levels (s-2)).cell levels b j =
        (ModelBank.seed (s-2)).cell ModelBank.length b j := by
      cases b
      · exact move _
      · exact move _
    rw [cell]
    exact packedSeed_sound left old b
  · have large : 4*s < j := by
      change ¬j < 1148 at old
      omega
    rw [profileSeed,ite_eq_right (not_le.mpr large),zero_div]
    exact frac_nonnegative _

theorem ordinary_support (rh : RiemannHypothesis) (theta : DyadicPrimeMass.Theta4)
    {levels Z z j s : ℕ} (peak : ℕ → ℕ → ℕ) (wide : ModelBank.length ≤ levels)
    (top : Z ≤ 8192) (left : 3 ≤ s) (right : s ≤ 15)
    (done_ : (segment (parameters levels peak) (s-2) 0 (initial levels (s-2)) Z).isSome = true)
    (cut : z ≤ Z) (lev : j < levels) :
    support CompletePrimes.score (profileSeed s) (schedule ScoredSieve.noClip z) true j ≤
      val (profileWord (parameters levels peak) (initial levels) z s j) := by
  rw [← ordinary_mask levels peak]
  exact support_of_channel rh theta (parameters levels peak) (initial levels) top (fun _ _ => rfl) left
    (fun b _ _ => seed_column wide left right b) done_ cut lev

theorem ordinary_support_of_run (rh : RiemannHypothesis) (theta : DyadicPrimeMass.Theta4)
    {levels z j s : ℕ} (peak : ℕ → ℕ → ℕ) (wide : ModelBank.length ≤ levels)
    (top : z ≤ 8192) (left : 3 ≤ s) (right : s ≤ 15) {final : Words}
    (done_ : segment (parameters levels peak) (s-2) 0 (initial levels (s-2)) z = some final)
    (lev : j < levels) :
    support CompletePrimes.score (profileSeed s) (schedule ScoredSieve.noClip z) true j ≤
      val (final.cell levels true j) := by
  have complete : (segment (parameters levels peak) (s-2) 0 (initial levels (s-2)) z).isSome=true := by
    rw [done_]
    rfl
  have h := ordinary_support rh theta peak wide top left right complete le_rfl lev
  simp only [profileWord, entry, words, done_, Option.getD_some] at h
  exact h

theorem ordinary_support_of_packets {z j s : ℕ} (p : ModelBank.Parameters)
    (physical : ∀ v ≤ z, (p.packet v).Sound (bucket v) ∧ ((p.packet v).ell 1=0 ↔ primes v=[]))
    (mask : Generic.mask p = ScoredSieve.noClip) (wide : ModelBank.length ≤ p.levels)
    (left : 3 ≤ s) (right : s ≤ 15) {final : Words}
    (done_ : segment p (s-2) 0 (initial p.levels (s-2)) z = some final)
    (lev : j < p.levels) :
    support CompletePrimes.score (profileSeed s) (schedule ScoredSieve.noClip z) true j ≤
      val (final.cell p.levels true j) := by
  have complete : (segment p (s-2) 0 (initial p.levels (s-2)) z).isSome = true := by
    rw [done_]
    rfl
  have h := support_of_packet_channel p (initial p.levels) physical left
    (fun b _ _ => seed_column wide left right b) complete le_rfl lev
  simpa only [mask,profileWord,entry,words,done_,Option.getD_some] using h

#print axioms ordinary_support
#print axioms ordinary_support_of_run
#print axioms ordinary_support_of_packets

end OppermannP2.D9CoarseProfile
