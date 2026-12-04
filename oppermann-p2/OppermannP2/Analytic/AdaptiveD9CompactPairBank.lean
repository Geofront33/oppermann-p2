import OppermannP2.Analytic.AdaptiveD9CompactReplay
import OppermannP2.Analytic.AdaptiveD9CompactPairCredit
import OppermannP2.Analytic.WideD9PairBanks.Box

/-! Ordinary support and lower harmonic errors at every compact-price
cutoff used by the low D9 certificate. -/

namespace OppermannP2.AdaptiveD9CompactPairBanks

open Finset LegendreP2 BrunBudget
open BlockSieve (V V_pos)
open AdaptiveD9VariableOrders.Pair (mask orders masksCorrect)
open AdaptiveD9CompactReplay (coefficient errorKind)
open AdaptivePackedAdvance (advance packSeed_get)
open AdaptivePackedStep (Output)
open HalfTable.Packed (Rows read)
open HalfTable (scale halfTableVolume quarterPrefix)
open AdaptivePairError (cut)
open AdaptivePairRepriced (Choice profile)
open AdaptiveLaneDensity (bin)
open private WideD9PairBanks.seeds_packed from OppermannP2.Analytic.WideD9PairBanks.Basic

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

noncomputable section

structure Lane (penalty : Bool) (kind : ℕ → Output) (input : Rows) where
  words : ℕ → Rows
  checked : ∀ {p : ℕ}, 48 ≤ p → p ≤ 66 →
    advance 625 (mask penalty) coefficient kind 0 (cut p) input = some (words p)

abbrev profileKind (_ : ℕ) : Output := .profile
abbrev errorSeed := AdaptivePackedFirstError.seed
abbrev ordinarySeed := AdaptivePairProfiles.input

theorem prefix_check {penalty : Bool} {kind oldKind : ℕ → Output} {input terminal : Rows}
    (same : ∀ v ≤ 96, kind v = oldKind v)
    (source : advance 625 (AdaptivePairOrders.mask penalty) AdaptiveProfileSeeds.ordinaryCoefficients
      oldKind 0 96 input = some terminal) :
    advance 625 (mask penalty) coefficient kind 0 96 input = some terminal := by
  refine (AdaptiveD9WidePairReplay.advance_agrees input ?_).trans source
  intro v _ hi
  change v ≤ 96 at hi
  exact ⟨AdaptiveD9VariableOrders.Pair.old_mask penalty (by omega),
    congrArg (·.ell) (AdaptiveD9CompactReplay.same_packet (by omega)),same v hi⟩

theorem error_prefix {penalty : Bool} {terminal : Rows}
    (source : advance 625 (AdaptivePairOrders.mask penalty) AdaptivePackedFirstError.coefficient
      AdaptivePackedFirstError.outputKind 0 96 errorSeed = some terminal) :
    advance 625 (mask penalty) coefficient errorKind 0 96 errorSeed = some terminal := by
  apply prefix_check _ source
  intro v hi
  unfold errorKind AdaptivePackedFirstError.outputKind
  rw [AdaptiveD9CompactReplay.same_packet (hi.trans (by decide))]

theorem brackets (penalty : Bool) {p : ℕ} (lo : 48 ≤ p) (hi : p ≤ 66) :
    AdaptiveSupport.Brackets (HalfTable.quarterPrefix (cut p)) (AdaptiveReplay.rows (orders penalty) (cut p)) := by
  have ok := AdaptiveD9IntegratedBrackets.verified_brackets (orders penalty) (v:=cut p) (show 4*(p+1) ≤ 280 by omega)
  rwa [AdaptiveReplay.prefix_eq_primesBelow (by unfold cut; omega : 4 < cut p)] at ok

theorem lower_harmonic {penalty : Bool}
    (lane : Lane penalty errorKind errorSeed) {p j : ℕ} (lo : 48 ≤ p) (hi : p ≤ 66) (fit : j < 625) :
    AdaptiveBracket.direction false * (AdaptiveSupport.harmonic (AdaptiveReplay.rows (orders penalty) (cut p) false j) -
      V (HalfTable.quarterPrefix (cut p))) ≤ V (HalfTable.quarterPrefix (cut p)) *
        AdaptiveWords.profileValue (read (lane.words p) false j ⌈/⌉ 32) := by
  have initial : ∀ sign i, i < 625 → read errorSeed sign i = AdaptiveD9CompactReplay.error (orders penalty) 0 sign i := by
    intro sign i _
    cases sign <;> simp [errorSeed,AdaptivePackedFirstError.seed,HalfTable.Packed.read,HalfTable.Packed.lane,
      AdaptiveD9CompactReplay.error,LegendreP2.FiniteSieve.SimdWords.digit]
  have eq := AdaptiveD9CompactReplay.error_readout (lane.checked lo hi) initial
    (fun v start pace sign choice _ inner => masksCorrect penalty start
      (show v ≤ 280 by change v ≤ 0+4*(p+1) at pace; omega) inner sign choice) false j fit
  simp only [Nat.zero_add] at eq
  have bound := AdaptiveD9CompactReplay.error_sound (orders penalty) (v:=cut p)
    (show 4*(p+1) ≤ 280 by omega) false j
  rw [AdaptiveReplay.prefix_eq_primesBelow (by unfold cut; omega : 4 < cut p), ←eq] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left (AdaptiveWords.error_to_profile _)
    (V_pos (fun _ h => (HalfTable.mem_quarterPrefix.mp h).1)).le)

theorem ordinary_support {penalty : Bool} {k : ℕ}
    (lane : Lane penalty profileKind (ordinarySeed k)) {p j : ℕ}
    (lo : 48 ≤ p) (hi : p ≤ 66) (klo : 1 ≤ k) (khi : k ≤ 15) (fit : j < 625) :
    AdaptiveSupport.profileWeight (fun q => (q:ℝ)⁻¹) (DeficitSupport.slackPrice 0 k) j
      (AdaptiveReplay.rows (orders penalty) (cut p) false j) ≤
    AdaptiveWords.profileValue (read (lane.words p) false j) := by
  have ok := WideD9PairBanks.seeds_packed ⟨k-1,by omega⟩
  simp only [Nat.sub_add_cancel klo] at ok
  obtain ⟨seed,packed⟩ := Option.isSome_iff_exists.mp ok
  have initial : ∀ sign i, i < 625 → read (ordinarySeed k) sign i =
      AdaptiveProfiles.profile (orders penalty) coefficient (AdaptiveProfileSeeds.ordinary k) 0 sign i := by
    intro sign i inside
    simpa only [ordinarySeed,AdaptivePairProfiles.input,packed,Option.getD_some,AdaptiveProfiles.profile] using
      packSeed_get packed sign inside
  have eq := AdaptivePackedAdvance.profile_sound (lane.checked lo hi) initial
    (fun v start pace sign choice _ inner => masksCorrect penalty start
      (show v ≤ 280 by change v ≤ 0+4*(p+1) at pace; omega) inner sign choice) false j fit
  simp only [Nat.zero_add] at eq
  rw [eq]
  exact AdaptiveD9CompactReplay.ordinary_support (orders penalty) k
    (show 4*(p+1) ≤ 280 by omega) false j

structure Banks where
  error : ∀ b : Bool, Lane b errorKind errorSeed
  ordinary : ∀ (b : Bool) (k : Fin 15), Lane b profileKind (ordinarySeed (k.val+1))

def errorRow (bank : Banks) (b : Bool) (p : ℕ) : Rows := (bank.error b).words p

def ordinaryRow (bank : Banks) (b : Bool) (p : ℕ) (k : Fin 15) : Rows := (bank.ordinary b k).words p

def supportWord (bank : Banks) (c : Choice) (k : Fin 15) : ℕ → Option ℕ
  | 0 => some (read (ordinaryRow bank c.penalty16 c.p k) false c.level)
  | 3 => some (fractionWord 623 1000)
  | _ => none

def Checked (bank : Banks) (a Z J Y : ℕ) (c : Choice) : Prop :=
  48 ≤ c.p ∧ c.p ≤ 66 ∧ c.p < c.q ∧ Z ≤ cut c.p ∧ Y+cut c.p+cut c.q ≤ J ∧
    48 ≤ c.level/4 ∧ c.level < 625 ∧ c.level%8 = 0 ∧ c.error ≤ scale ∧
    c.error = read (errorRow bank c.penalty16 c.p) false c.level ⌈/⌉ 32 ∧
    AdaptiveD9VariablePairSpatial.spatialAt Z a c.p c.q c.level (fun k => (profile c k).2) = some c.spatial ∧
    ∀ k : Fin 15, supportWord bank c k (profile c (k.val+1)).1 = some (profile c (k.val+1)).2

instance (bank : Banks) (a Z J Y : ℕ) (c : Choice) : Decidable (Checked bank a Z J Y c) := by
  unfold Checked
  infer_instance

private theorem count (bank : Banks) (c : Choice) {k kind w : ℕ}
    (lo : 48 ≤ c.p) (hi : c.p ≤ 66) (big : 48 ≤ c.level/4) (fit : c.level < 625) (step : c.level%8=0)
    (klo : 1 ≤ k) (khi : k ≤ 15) (valid : supportWord bank c ⟨k-1,by omega⟩ kind = some w) :
    ((bin (AdaptiveReplay.rows (orders c.penalty16) (cut c.p) false c.level) (c.level/4-k)).card:ℝ) ≤
      value w*(2:ℝ)^(c.level/4-k:ℕ) := by
  let rows := AdaptiveReplay.rows (orders c.penalty16) (cut c.p)
  let t : Fin 15 := ⟨k-1,by omega⟩
  have idx : t.val+1=k := by dsimp [t]; omega
  have bracket := brackets c.penalty16 lo hi
  have hKind : kind=0 ∨ kind=3 := by
    rcases kind with _ | (_ | (_ | (_ | kind))) <;> simp [supportWord] at valid ⊢
  rcases hKind with rfl | rfl
  · have wEq : read (ordinaryRow bank c.penalty16 c.p t) false c.level = w := by
      simpa only [supportWord,Option.some.injEq] using valid
    have raw := ordinary_support (bank.ordinary c.penalty16 t) lo hi (Nat.succ_pos _) (Nat.succ_le_of_lt t.isLt) fit
    let bill (slack word : ℕ) := AdaptiveSupport.profileWeight (fun q => (q:ℝ)⁻¹)
      (DeficitSupport.slackPrice 0 slack) c.level (rows false c.level) ≤ AdaptiveWords.profileValue word
    have certified : bill k w := Eq.mp (congrArg₂ bill idx wEq) raw
    have actual := AdaptiveLaneDensity.of_profile
      (fun _ h => (HalfTable.mem_quarterPrefix.mp h).1) bracket false (by omega : k ≤ c.level/4)
      (by omega : c.level ≤ 4*(c.level/4)) w certified
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using actual
  · have wEq : fractionWord 623 1000 = w := by simpa only [supportWord,Option.some.injEq] using valid
    have actual := AdaptivePairD6Support.squarefree_count (j:=c.level) bracket false (r:=c.level/4-k) (by omega)
    have rounded : (0.623:ℝ) ≤ value w := by
      rw [←wEq,show (0.623:ℝ)=623/1000 by norm_num]
      simpa only [Nat.cast_ofNat] using fractionWord_sound 623 1000 (by decide)
    exact actual.trans (mul_le_mul_of_nonneg_right rounded (by positivity))

def price (Z J Y : ℕ) (c : Choice) : ℕ :=
  AdaptiveD9CompactPairCredit.refundWord Z J Y c.p c.q 1 c.error c.spatial

theorem sound (bank : Banks)
    {n A a Z J Y : ℕ} (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1)) (height : 2^a ≤ (n^2+2*n)^4)
    (zlo : 190 ≤ Z) (c : Choice) (checked : Checked bank a Z J Y c) :
    (price Z J Y c:ℝ)*Y*halfTableVolume n Z ≤ (scale:ℝ)*
      ∑ r ∈ FineD9.ledgerPairs Z J Y with FineD9.primePairBit r=(c.p,c.q),SieveMass.pairRefundMass n A J Y r := by
  obtain ⟨lo,hi,pq,zfit,gap,large,fit,step,efit,error,spatial,support⟩ := checked
  have relative := lower_harmonic (j:=c.level) (bank.error c.penalty16) lo hi fit
  unfold errorRow at error
  rw [←error] at relative
  apply AdaptiveD9CompactPairCredit.of_counts hn hA height zlo zfit (by omega : 47 ≤ c.p) pq gap (by omega) step efit
    (brackets c.penalty16 lo hi) relative _ _ spatial
  intro k hk
  obtain ⟨start,finish⟩ := mem_Icc.mp hk
  have v := support ⟨k-1,by omega⟩
  dsimp only at v
  rw [Nat.sub_add_cancel start] at v
  exact count bank c lo hi large fit step start finish v


#print axioms brackets
#print axioms sound

end
end OppermannP2.AdaptiveD9CompactPairBanks
