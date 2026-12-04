import OppermannP2.Analytic.AdaptiveD9CompactRows.PairsPlainError

/-! Extend the integrated plain error lane through the last three pair cuts.
The modulus bins at these cuts use their squarefree bound. -/

namespace OppermannP2.D9Terminal.AnalyticPairHigh

open Finset LegendreP2 BrunBudget
open LegendreP2.BlockSieve (V V_pos)
open AdaptiveD9VariableOrders.Pair (mask orders masksCorrect)
open AdaptiveD9CompactReplay (coefficient errorKind)
open AdaptivePackedAdvance (advance advance_join)
open AdaptivePairError (cut)
open AdaptivePairRepriced (Choice)
open AdaptiveLaneDensity (bin)
open HalfTable.Packed (Rows read)
open HalfTable (quarterPrefix scale halfTableVolume)
open FineD9 (ledgerPairs primePairBit)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

checkD9Tail% 625, 268, 280, 4, (mask false), coefficient, errorKind,
  AdaptiveD9CompactRows.PairsPlainError.SignedError.Tail.row268

noncomputable def errorRowAt (p : ℕ) : Rows :=
  match p with
  | 67 => row272
  | 68 => row276
  | 69 => row280
  | _ => (0,0)

private theorem row_checked {p : ℕ} (lo : 67 ≤ p) (hi : p ≤ 69) :
    advance 625 (mask false) coefficient errorKind 0 (cut p) AdaptiveD9CompactPairBanks.errorSeed =
      some (errorRowAt p) := by
  have previous := AdaptiveD9CompactRows.PairsPlainError.SignedError.lane.checked
    (p:=66) (by decide) (by decide)
  change advance 625 (mask false) coefficient errorKind 0 268 AdaptiveD9CompactPairBanks.errorSeed =
    some AdaptiveD9CompactRows.PairsPlainError.SignedError.Tail.row268 at previous
  interval_cases p
  · exact advance_join 625 (mask false) coefficient errorKind 0 268 4 _ _ _ previous through272
  · exact advance_join 625 (mask false) coefficient errorKind 0 268 8 _ _ _ previous through276
  · exact advance_join 625 (mask false) coefficient errorKind 0 268 12 _ _ _ previous through280

private theorem harmonic {p j : ℕ} (lo : 67 ≤ p) (hi : p ≤ 69) (fit : j < 625) :
    AdaptiveBracket.direction false * (AdaptiveSupport.harmonic (AdaptiveReplay.rows (orders false) (cut p) false j) -
      V (quarterPrefix (cut p))) ≤ V (quarterPrefix (cut p)) *
        AdaptiveWords.profileValue (read (errorRowAt p) false j ⌈/⌉ 32) := by
  have initial : ∀ sign i, i < 625 → read AdaptiveD9CompactPairBanks.errorSeed sign i =
      AdaptiveD9CompactReplay.error (orders false) 0 sign i := by
    intro sign i _
    cases sign <;> simp [AdaptiveD9CompactPairBanks.errorSeed,AdaptivePackedFirstError.seed,
      HalfTable.Packed.read,HalfTable.Packed.lane,AdaptiveD9CompactReplay.error,LegendreP2.FiniteSieve.SimdWords.digit]
  have eq := AdaptiveD9CompactReplay.error_readout (row_checked lo hi) initial
    (fun v start pace sign choice _ inner => masksCorrect false start
      (show v ≤ 280 by change v ≤ 0+4*(p+1) at pace; omega) inner sign choice) false j fit
  simp only [Nat.zero_add] at eq
  have bound := AdaptiveD9CompactReplay.error_sound (orders false) (v:=cut p)
    (show 4*(p+1) ≤ 280 by omega) false j
  rw [AdaptiveReplay.prefix_eq_primesBelow (by unfold cut; omega : 4 < cut p), ←eq] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left (AdaptiveWords.error_to_profile _)
    (V_pos (fun _ h => (HalfTable.mem_quarterPrefix.mp h).1)).le)

def density (_ : ℕ) : ℕ := fractionWord 623 1000

def Checked (a Z J Y : ℕ) (c : Choice) : Prop :=
  67 ≤ c.p ∧ c.p ≤ 69 ∧ c.p < c.q ∧ Z ≤ cut c.p ∧ Y+cut c.p+cut c.q ≤ J ∧
    48 ≤ c.level/4 ∧ c.level < 625 ∧ c.level%8 = 0 ∧ c.error ≤ scale ∧
    c.error = read (errorRowAt c.p) false c.level ⌈/⌉ 32 ∧
    AdaptiveD9VariablePairSpatial.spatialAt Z a c.p c.q c.level density = some c.spatial

noncomputable instance (a Z J Y : ℕ) (c : Choice) : Decidable (Checked a Z J Y c) := by
  unfold Checked
  infer_instance

theorem sound {n A a Z J Y : ℕ} (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1))
    (height : 2^a ≤ (n^2+2*n)^4) (zlo : 190 ≤ Z) (c : Choice) (checked : Checked a Z J Y c) :
    (AdaptiveD9CompactPairBanks.price Z J Y c:ℝ)*Y*halfTableVolume n Z ≤
      (scale:ℝ)*∑ r ∈ ledgerPairs Z J Y with primePairBit r=(c.p,c.q),SieveMass.pairRefundMass n A J Y r := by
  obtain ⟨lo,hi,pq,zfit,gap,large,fit,step,efit,error,spatial⟩ := checked
  have relative := harmonic (j:=c.level) lo hi fit
  rw [←error] at relative
  have brackets : AdaptiveSupport.Brackets (quarterPrefix (cut c.p))
      (AdaptiveReplay.rows (orders false) (cut c.p)) := by
    have ok := AdaptiveD9IntegratedBrackets.verified_brackets (orders false) (v:=cut c.p)
      (show 4*(c.p+1) ≤ 280 by omega)
    rwa [AdaptiveReplay.prefix_eq_primesBelow (by unfold cut; omega : 4 < cut c.p)] at ok
  exact AdaptiveD9CompactPairCredit.of_counts hn hA height zlo zfit (by omega : 47 ≤ c.p) pq gap
    (by omega) step efit brackets relative density (fun k hk => by
      have room := (mem_Icc.mp hk).2
      have count := AdaptivePairD6Support.squarefree_count (j:=c.level) brackets false
        (r:=c.level/4-k) (by omega)
      have rounded : (0.623:ℝ) ≤ value (density k) := by
        rw [show (0.623:ℝ)=623/1000 by norm_num]
        simpa only [density,Nat.cast_ofNat] using fractionWord_sound 623 1000 (by decide)
      exact count.trans (mul_le_mul_of_nonneg_right rounded (by positivity))) spatial

#print axioms sound

end OppermannP2.D9Terminal.AnalyticPairHigh
