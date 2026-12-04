import OppermannP2.Analytic.WideD9PairBanks.Basic
import OppermannP2.Analytic.AdaptiveD9VariablePairRefund
import OppermannP2.Analytic.AdaptivePairRepriced

/-! Use the saved ordinary support at each active pair cutoff, whether
before or after the outer-packet transition. -/

namespace OppermannP2.WideD9PairBanks

open Finset LegendreP2 BrunBudget
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open AdaptiveD9SharpMass (StrongTheta)
open AdaptiveD9WidePairReplay (errorKind)
open HalfTable.Packed (read Rows)
open HalfTable (scale halfTableVolume quarterPrefix)
open AdaptivePairError (cut)
open AdaptivePairRepriced (Choice profile)
open AdaptiveLaneDensity (bin)
open BlockSieve (V)

noncomputable section

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

structure Banks where
  error : ∀ b : Bool, Lane b errorKind errorSeed
  ordinary : ∀ (b : Bool) (k : Fin 15), Lane b profileKind (ordinarySeed (k.val+1))

def boxOrders (b : Bool) (p : ℕ) : AdaptiveReplay.Orders :=
  if p ≤ 61 then AdaptivePairOrders.orders b else AdaptiveD9VariableOrders.Pair.orders b

def errorRow (bank : Banks) (b : Bool) (p : ℕ) : Rows :=
  if p ≤ 61 then AdaptivePairError.table b p else (bank.error b).words p

def ordinaryRow (bank : Banks) (b : Bool) (p : ℕ) (k : Fin 15) : Rows :=
  if p ≤ 61 then (AdaptivePairProfileTables.ordinary b k).read p else (bank.ordinary b k).words p

def supportWord (bank : Banks) (c : Choice) (k : Fin 15) : ℕ → Option ℕ
  | 0 => some (read (ordinaryRow bank c.penalty16 c.p k) false c.level)
  | 3 => some (fractionWord 623 1000)
  | _ => none

def Checked (bank : Banks) (a Z J Y : ℕ) (c : Choice) : Prop :=
  47 ≤ c.p ∧ c.p ≤ 69 ∧ c.p < c.q ∧ Z ≤ cut c.p ∧ Y+cut c.p+cut c.q ≤ J ∧
    48 ≤ c.level/4 ∧ c.level < 625 ∧ c.level%8 = 0 ∧ c.error ≤ scale ∧
    c.error = read (errorRow bank c.penalty16 c.p) false c.level ⌈/⌉ 32 ∧
    AdaptiveD9VariablePairSpatial.spatialAt Z a c.p c.q c.level (fun k => (profile c k).2) = some c.spatial ∧
    ∀ k : Fin 15, supportWord bank c k (profile c (k.val+1)).1 = some (profile c (k.val+1)).2

instance (bank : Banks) (a Z J Y : ℕ) (c : Choice) : Decidable (Checked bank a Z J Y c) := by
  unfold Checked
  infer_instance

private theorem box_brackets (root : ThetaRoot) (b : Bool) {p : ℕ} (lo : 47 ≤ p) (hi : p ≤ 69) :
    AdaptiveSupport.Brackets (quarterPrefix (cut p)) (AdaptiveReplay.rows (boxOrders b p) (cut p)) := by
  by_cases old : p ≤ 61
  · simpa only [boxOrders,ite_eq_left old] using AdaptivePairError.brackets root b lo old
  · simpa only [boxOrders,ite_eq_right old] using brackets root b (by omega : 62 ≤ p) hi

private theorem box_harmonic (theta : Theta4) (root : ThetaRoot) (bank : Banks) (b : Bool) {p j : ℕ}
    (lo : 47 ≤ p) (hi : p ≤ 69) (fit : j < 625) :
    AdaptiveBracket.direction false * (AdaptiveSupport.harmonic (AdaptiveReplay.rows (boxOrders b p) (cut p) false j) -
      V (quarterPrefix (cut p))) ≤ V (quarterPrefix (cut p))*
        AdaptiveWords.profileValue (read (errorRow bank b p) false j ⌈/⌉ 32) := by
  by_cases old : p ≤ 61
  · simpa only [boxOrders,errorRow,ite_eq_left old] using AdaptivePairError.lower_harmonic root b lo old fit
  · simpa only [boxOrders,errorRow,ite_eq_right old] using lower_harmonic theta root (bank.error b) (by omega : 62 ≤ p) hi fit

private theorem box_ordinary (theta : Theta4) (root : ThetaRoot) (bank : Banks) (b : Bool)
    {p j : ℕ} (lo : 47 ≤ p) (hi : p ≤ 69) (fit : j < 625) (k : Fin 15) :
    AdaptiveSupport.profileWeight (fun q => (q:ℝ)⁻¹) (DeficitSupport.slackPrice 0 (k.val+1)) j
      (AdaptiveReplay.rows (boxOrders b p) (cut p) false j) ≤
      AdaptiveWords.profileValue (read (ordinaryRow bank b p k) false j) := by
  by_cases old : p ≤ 61
  · let prior := AdaptivePairProfileTables.ordinary b k
    have previous := AdaptivePairProfiles.support (penalty:=b) (v:=cut p) (j:=j) (w:=prior.read p)
      root (k:=k.val+1) (Nat.succ_pos _) (Nat.succ_le_of_lt k.isLt)
      (by unfold cut; omega) (prior.checked lo old) false fit
    simpa only [ordinaryRow,boxOrders,ite_eq_left old] using previous
  · simpa only [ordinaryRow,boxOrders,ite_eq_right old] using
      ordinary_support theta root (bank.ordinary b k) (by omega : 62 ≤ p) hi
        (Nat.succ_pos _) (Nat.succ_le_of_lt k.isLt) fit

private theorem count (theta : Theta4) (root : ThetaRoot) (bank : Banks) (c : Choice) {k kind w : ℕ}
    (lo : 47 ≤ c.p) (hi : c.p ≤ 69) (big : 48 ≤ c.level/4) (fit : c.level < 625) (step : c.level%8=0)
    (klo : 1 ≤ k) (khi : k ≤ 15) (valid : supportWord bank c ⟨k-1,by omega⟩ kind = some w) :
    ((bin (AdaptiveReplay.rows (boxOrders c.penalty16 c.p) (cut c.p) false c.level) (c.level/4-k)).card:ℝ) ≤
      value w*(2:ℝ)^(c.level/4-k:ℕ) := by
  let rows := AdaptiveReplay.rows (boxOrders c.penalty16 c.p) (cut c.p)
  let t : Fin 15 := ⟨k-1,by omega⟩
  have idx : t.val+1=k := by dsimp [t]; omega
  have bracket := box_brackets root c.penalty16 lo hi
  have hKind : kind=0 ∨ kind=3 := by
    rcases kind with _ | (_ | (_ | (_ | kind))) <;> simp [supportWord] at valid ⊢
  rcases hKind with rfl | rfl
  · have wEq : read (ordinaryRow bank c.penalty16 c.p t) false c.level = w := by
      simpa only [supportWord,Option.some.injEq] using valid
    have certified := box_ordinary theta root bank c.penalty16 lo hi fit t
    rw [idx,wEq] at certified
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
  AdaptiveD9VariablePairScore.refundWord Z J Y c.p c.q 1 c.error c.spatial

theorem sound (theta : Theta4) (root : ThetaRoot) (strong : StrongTheta) (bank : Banks)
    {n A a Z J Y : ℕ} (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1)) (height : 2^a ≤ (n^2+2*n)^4)
    (zlo : 190 ≤ Z) (c : Choice) (checked : Checked bank a Z J Y c) :
    (price Z J Y c:ℝ)*Y*halfTableVolume n Z ≤ (scale:ℝ)*
      ∑ r ∈ FineD9.ledgerPairs Z J Y with FineD9.primePairBit r=(c.p,c.q),SieveMass.pairRefundMass n A J Y r := by
  obtain ⟨lo,hi,pq,zfit,gap,large,fit,step,efit,error,spatial,support⟩ := checked
  have relative := box_harmonic (j:=c.level) theta root bank c.penalty16 lo hi fit
  rw [←error] at relative
  apply AdaptiveD9VariablePairRefund.of_counts theta root strong hn hA height zlo zfit lo pq gap (by omega) step efit
    (box_brackets root c.penalty16 lo hi) relative _ _ spatial
  intro k hk
  obtain ⟨start,finish⟩ := mem_Icc.mp hk
  have v := support ⟨k-1,by omega⟩
  dsimp only at v
  rw [Nat.sub_add_cancel start] at v
  exact count theta root bank c lo hi large fit step start finish v

#print axioms sound

end
end OppermannP2.WideD9PairBanks
