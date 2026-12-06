import OppermannP2.Analytic.ScoreSievePacketBudget
import OppermannP2.Analytic.ScoreSievePhysicalAxes
import OppermannP2.Analytic.ScoreSieveWordMasksCoefficients
import OppermannP2.Analytic.ScoreSieveWordMasksGeometry
import OppermannP2.Analytic.ScoreSieveKeyCode

/-! The finite comparison packets on the actual integer axes. -/

namespace OppermannP2.ScoreSievePhysicalPackets

open Finset Real LegendreP2.Comparison TentTailCount
open LegendreP2.NestedGeometry («after»)
open ScoreSievePhysicalAxes ScoreSievePhysical ScoreSieveLevels ScoreSieveWordMasks
open ScoreSieveScoreGeometry (scoreSum scaledIntCharge)
open EulerScoreLaw (charge delta)
open private top_eq bot_eq from OppermannP2.Analytic.ScoreSieveWordMasksSeams
open private bounded_add bounded_ext from OppermannP2.Analytic.ScoreSieveWordMasksTransport
open scoped Classical

noncomputable section

def rowWord (m : ℕ) : List ℕ := m.primeFactors.sort (· ≥ ·)

def columnWord (n c : ℕ) : List ℕ :=
  (c.primeFactors ∩ ordinarySet (reference n)).sort (· ≥ ·)

def mark (n c : ℕ) : ℕ := product (c.primeFactors \ ordinarySet (reference n))

def rowOK (n m : ℕ) : Prop := 0 < m ∧ Squarefree m ∧ m.primeFactors ⊆ ordinarySet (reference n)

def columnOK (c : ℕ) : Prop := 0 < c ∧ Squarefree c

def addrSize (n : ℕ) : ℕ := ⌈1104 * logReference n⌉₊

def clipped (n k : ℕ) : ℕ := min (addrSize n - 1) k

def threshold (n : ℕ) : ℝ := ScoreSieveDyadicBudget.alpha * logReference n

def factorScore : ℕ → ℝ := scaledIntCharge delta charge

def above (n : ℕ) (xs : List ℕ) : Prop := threshold n ≤ scoreSum factorScore xs

def rowFactor (n m : ℕ) (localGuard : Prop) : ℝ :=
  if rowOK n m ∧ localGuard then (-1:ℝ)^(rowWord m).length else 0

def baseFactor (n c : ℕ) (localGuard : Prop) : ℝ :=
  if columnOK c ∧ mark n c = 1 ∧ localGuard then 0.896*(-1:ℝ)^(columnWord n c).length else 0

def markedFactor (n c : ℕ) (localGuard : Prop) : ℝ :=
  if columnOK c ∧ mark n c ∈ markedPrimes (logReference n) ∧ localGuard then
    -markWeight (logReference n) (mark n c)*(-1:ℝ)^(columnWord n c).length else 0

theorem rowFactor_norm (n m : ℕ) (localGuard : Prop) : ‖(rowFactor n m localGuard:ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  unfold rowFactor
  split_ifs <;> simp

theorem baseFactor_abs (n c : ℕ) (localGuard : Prop) : |baseFactor n c localGuard| ≤ 0.896 := by
  unfold baseFactor
  split_ifs <;> norm_num [abs_mul, abs_pow]

theorem markedFactor_abs {n : ℕ} (lp : 0 < logReference n) (c : ℕ) (localGuard : Prop) :
    |markedFactor n c localGuard| ≤ 0.74 := by
  unfold markedFactor
  split_ifs with h
  · obtain ⟨pos,hi⟩ := markWeight_bounds lp h.2.1
    simpa only [abs_mul,abs_neg,abs_pow,abs_of_pos pos,abs_one,one_pow,mul_one] using hi
  · norm_num

def packetSize (two : Bool) : ℕ := if two then 2 else 1

def prefixWord (two : Bool) (m : ℕ) : List ℕ := (rowWord m).take (packetSize two)

def suffixWord (two : Bool) (m : ℕ) : List ℕ := (rowWord m).drop (packetSize two)

def prefixParity (b two : Bool) : Bool := if two then b else !b

def middleLocal (n : ℕ) (xs : List ℕ) : Prop :=
  ∃ p tail, xs = p::tail ∧ threshold n/3 < factorScore p

def mixedLocal (n : ℕ) (two : Bool) (m : ℕ) : Prop :=
  (prefixWord two m).length = packetSize two ∧ MixedRow factorScore (threshold n) (prefixWord two m) (suffixWord two m)

def binArg (terminal : ℕ → ℤ) (xs : List ℕ) (k : ℕ) : ℕ :=
  (bin xs.toFinset (actualKey terminal) k).card-1

def frontGate (n : ℕ) (terminal : ℕ → ℤ) (m c : ℕ) : ℂ :=
  let key := actualKey terminal
  let s := rowWord m
  let t := columnWord n c
  let a := bot key s
  let b := top key t
  seamWeight (clipped n b) (clipped n a)
    (bit (CodeEligible terminal a)*tieWeight (binArg terminal s a) (binArg terminal t b))

def mixedGate (n : ℕ) (terminal : ℕ → ℤ) (two : Bool) (m c : ℕ) : ℂ :=
  let key := actualKey terminal
  let xs := rowWord m
  let t := columnWord n c
  let u := bot key (prefixWord two m)
  let v := top key (suffixWord two m)
  let q := top key t
  let w := bot key t
  let l (a : ℕ) := binArg terminal xs a
  let r (a : ℕ) := binArg terminal t a
  twoSeamWeight (clipped n q) (clipped n u) (clipped n v) (clipped n w)
    (bit (CodeEligible terminal u)*tieWeight (l u) (r q))
    (bit (CodeEligible terminal v)*tieWeight (l v) (r w))
    (bit (CodeEligible terminal u)*bit (CodeEligible terminal v)*
      jointTie (clipped n u) (clipped n v) (l u) (l v) (l u) (r q) (r w) (r q))

def levelMax (n : ℕ) : ℕ := base (logReference n)

def markedLevel (n c : ℕ) : ℕ := marked (logReference n) (mark n c)

def frontLevels (n : ℕ) (terminal : ℕ → ℤ) (b parity : Bool) (level : ℕ → ℕ) (m c : ℕ) : ℂ :=
  prefixMask terminal charge (levelMax n) b rowWord level m c *
  middleMask terminal charge (levelMax n) parity rowWord (columnWord n) level m c

def rowLevel (n : ℕ) (terminal : ℕ → ℤ) (b : Bool) (level : ℕ → ℕ) (m c : ℕ) : ℂ :=
  prefixMask terminal charge (levelMax n) b rowWord level m c

def mixedLevels (n : ℕ) (terminal : ℕ → ℤ) (b two parity : Bool) (level : ℕ → ℕ) (m c : ℕ) : ℂ :=
  levelMask terminal charge (levelMax n) (level c) b (prefixParity b two) parity
    (prefixWord two m) (columnWord n c) (suffixWord two m)

def frontPacket (n : ℕ) (terminal : ℕ → ℤ) (parity : Bool) (m c : ℕ) (shift : ℕ := 0) : ℂ :=
  let common := FrontRow factorScore (threshold n) (rowWord m)
  frontGate n terminal m c *
    ((rowFactor n m (common ∧ «after» false (rowWord m) = parity):ℂ) * (baseFactor n c True:ℂ) *
      frontLevels n terminal false parity (fun _ => levelMax n - shift) m c +
    (rowFactor n m (common ∧ «after» true (rowWord m) = parity):ℂ) * (markedFactor n c True:ℂ) *
      frontLevels n terminal true parity (fun c => markedLevel n c - shift) m c)

def mixedPacket (n : ℕ) (terminal : ℕ → ℤ) (flags : Bool × Bool) (m c : ℕ) (shift : ℕ := 0) : ℂ :=
  let two := flags.1
  let par := flags.2
  let allowed := middleLocal n (columnWord n c)
  (rowFactor n m (mixedLocal n two m):ℂ) * mixedGate n terminal two m c *
    ((baseFactor n c (allowed ∧ «after» (prefixParity false two) (columnWord n c) = par):ℂ) *
      mixedLevels n terminal false two par (fun _ => levelMax n - shift) m c +
    (markedFactor n c (allowed ∧ «after» (prefixParity true two) (columnWord n c) = par):ℂ) *
      mixedLevels n terminal true two par (fun c => markedLevel n c - shift) m c)

def emptyPacket (n : ℕ) (terminal : ℕ → ℤ) (two : Bool) (m c : ℕ) (shift : ℕ := 0) : ℂ :=
  let allowed := columnWord n c = []
  (rowFactor n m (mixedLocal n two m ∧ middleLocal n (suffixWord two m)):ℂ) *
    ((baseFactor n c allowed:ℂ)*rowLevel n terminal false (fun _ => levelMax n - shift) m c +
      (markedFactor n c allowed:ℂ)*rowLevel n terminal true (fun c => markedLevel n c - shift) m c)

def belowPacket (n : ℕ) (terminal : ℕ → ℤ) (m c : ℕ) (shift : ℕ := 0) : ℂ :=
  let allowed := columnWord n c = []
  (rowFactor n m (scoreSum factorScore (rowWord m) < threshold n):ℂ) *
    ((baseFactor n c allowed:ℂ)*rowLevel n terminal false (fun _ => levelMax n - shift) m c +
      (markedFactor n c allowed:ℂ)*rowLevel n terminal true (fun c => markedLevel n c - shift) m c)

def crossedPacket (n : ℕ) (terminal : ℕ → ℤ) (m c : ℕ) (shift : ℕ := 0) : ℂ :=
  (∑ p : Bool × Bool, mixedPacket n terminal p m c shift) +
    (∑ p : Bool, frontPacket n terminal p m c shift) + ∑ p : Bool, emptyPacket n terminal p m c shift

theorem size_ok {n : ℕ} (height : 1000 ≤ logReference n) : levelMax n+2 < addrSize n :=
  base_with_sentinels_lt_at_1000 height

theorem padding {n : ℕ} (height : 1000 ≤ logReference n) :
    Padding (addrSize n) (1104*logReference n) := ⟨by linarith only [height],rfl⟩

theorem addrSize_pos {n : ℕ} (height : 1000 ≤ logReference n) : 0 < addrSize n :=
  (Nat.zero_le _).trans_lt (size_ok height)

theorem clipped_lt {n : ℕ} (height : 1000 ≤ logReference n) (k : ℕ) : clipped n k < addrSize n :=
  (min_le_left ..).trans_lt (Nat.pred_lt (addrSize_pos height).ne')

theorem actual_key_lt {n : ℕ} (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (height : 1000 ≤ logReference n) {terminal : ℕ → ℤ}
    (supported : ∀ p ∈ ScoreSieveFirstLayer.primesBelow (cutoff n),
      ∃ w > 0, (terminal p,w) ∈ EulerScoreLaw.law p)
    {p : ℕ} (mem : p ∈ ordinarySet (reference n)) : actualKey terminal p < addrSize n := by
  have inPrimes : p ∈ ScoreSieveFirstLayer.primesBelow (cutoff n) := List.mem_toFinset.mp mem
  obtain ⟨w,wp,hw⟩ := supported p inPrimes
  obtain ⟨prime,atLeast3,below⟩ := mem_ordinarySet.mp mem
  exact ScoreSieveKeyCode.code_lt_padding_at_1000 theta height prime atLeast3 below hw wp

theorem clipped_top_eq {n : ℕ} {key : ℕ → ℕ} {xs : List ℕ}
    (small : ∀ p ∈ xs, key p < addrSize n) : clipped n (top key xs) = top key xs := by
  by_cases h : xs = []
  · simp [h,top,clipped]
  · rw [top_eq h,clipped,min_eq_right (by have := small _ (List.head_mem h); omega)]

theorem clipped_bot_eq {n : ℕ} {key : ℕ → ℕ} {xs : List ℕ}
    (small : ∀ p ∈ xs, key p < addrSize n) : clipped n (bot key xs) = bot key xs := by
  by_cases h : xs = []
  · simp [h,bot,clipped]
  · rw [bot_eq h,clipped,min_eq_right (by have := small _ (List.getLast_mem h); omega)]

private theorem transport_row_factor {α β : Type*} {I : Finset α} {J : Finset β}
    {K : α → β → ℂ} {S : ℝ} (hK : Bounded I J K S)
    (n : ℕ) (read : α → ℕ) (guard : ℕ → Prop) :
    Bounded I J (fun i j => (rowFactor n (read i) (guard (read i)):ℂ)*K i j) S := by
  simpa only [mul_one] using transport_local hK
    (fun i => (rowFactor n (read i) (guard (read i)):ℂ)) (fun _ => 1)
    (fun _ => rowFactor_norm _ _ _) (by simp)

private theorem transport_row_only {α β : Type*} {I : Finset α} {J : Finset β}
    {K : α → β → ℂ} {S : ℝ} (hK : Bounded I J K S) (hS : 0 ≤ S)
    {n : ℕ} (height : 1000 ≤ logReference n) (terminal : ℕ → ℤ)
    (readRow : α → ℕ) (readColumn : β → ℕ) (guard : ℕ → Prop) (shift : ℕ := 0) :
    Bounded I J (fun i j =>
      let m := readRow i
      let c := readColumn j
      let allowed := columnWord n c = []
      (rowFactor n m (guard m):ℂ) *
        ((baseFactor n c allowed:ℂ)*rowLevel n terminal false (fun _ => levelMax n - shift) m c +
          (markedFactor n c allowed:ℂ)*rowLevel n terminal true (fun c => markedLevel n c - shift) m c) * K i j)
      (ScoreSieveSpatialBudget.below (ScoreSieveSpatialBudget.comparison (logReference n))*S) := by
  haveI : NeZero (addrSize n) := ⟨(addrSize_pos height).ne'⟩
  have lp : 0 < logReference n := by linarith only [height]
  have h := transport_weighted_row_pair hK hS (padding height) (size_ok height) terminal charge
    (fun i => rowWord (readRow i)) (levelMax n - shift) (fun j => markedLevel n (readColumn j) - shift)
    (fun j => baseFactor n (readColumn j) (columnWord n (readColumn j) = []))
    (fun j => markedFactor n (readColumn j) (columnWord n (readColumn j) = []))
    (fun j _ => baseFactor_abs ..) (fun j _ => markedFactor_abs lp ..)
  have result := transport_row_factor h n readRow guard
  apply bounded_ext result
  intro i j
  dsimp only [rowLevel,prefixMask]
  ring

theorem transport_below {α β : Type*} {I : Finset α} {J : Finset β}
    {K : α → β → ℂ} {S : ℝ} (hK : Bounded I J K S) (hS : 0 ≤ S)
    {n : ℕ} (height : 1000 ≤ logReference n) (terminal : ℕ → ℤ)
    (readRow : α → ℕ) (readColumn : β → ℕ) (shift : ℕ := 0) :
    Bounded I J (fun i j => belowPacket n terminal (readRow i) (readColumn j) shift*K i j)
      (ScoreSieveSpatialBudget.below (ScoreSieveSpatialBudget.comparison (logReference n))*S) :=
  transport_row_only hK hS height terminal readRow readColumn
    (fun m => scoreSum factorScore (rowWord m) < threshold n) shift

theorem transport_empty {α β : Type*} {I : Finset α} {J : Finset β}
    {K : α → β → ℂ} {S : ℝ} (hK : Bounded I J K S) (hS : 0 ≤ S)
    {n : ℕ} (height : 1000 ≤ logReference n) (terminal : ℕ → ℤ)
    (readRow : α → ℕ) (readColumn : β → ℕ) (two : Bool) (shift : ℕ := 0) :
    Bounded I J (fun i j => emptyPacket n terminal two (readRow i) (readColumn j) shift*K i j)
      (ScoreSieveSpatialBudget.below (ScoreSieveSpatialBudget.comparison (logReference n))*S) :=
  transport_row_only hK hS height terminal readRow readColumn
    (fun m => mixedLocal n two m ∧ middleLocal n (suffixWord two m)) shift

theorem transport_front {α β : Type*} {I : Finset α} {J : Finset β}
    {K : α → β → ℂ} {S : ℝ} (hK : Bounded I J K S) (hS : 0 ≤ S)
    {n : ℕ} (height : 1000 ≤ logReference n) (terminal : ℕ → ℤ)
    (readRow : α → ℕ) (readColumn : β → ℕ) (parity : Bool) (shift : ℕ := 0) :
    let J₀ := ScoreSieveSpatialBudget.comparison (logReference n)
    Bounded I J (fun i j => frontPacket n terminal parity (readRow i) (readColumn j) shift*K i j)
      (0.896*((J₀+1)*J₀*S)+0.74*((J₀+1)*J₀*J₀*S)) := by
  intro J₀
  haveI : NeZero (addrSize n) := ⟨(addrSize_pos height).ne'⟩
  let s (i : α) := rowWord (readRow i)
  let t (j : β) := columnWord n (readColumn j)
  let a (i : α) := bot (actualKey terminal) (s i)
  let b (j : β) := top (actualKey terminal) (t j)
  let guard (state : Bool) (m : ℕ) := FrontRow factorScore (threshold n) (rowWord m) ∧
    «after» state (rowWord m) = parity
  have lp : 0 < logReference n := by linarith only [height]
  have one (state : Bool) (level : AxisLevel β) :=
    transport_front_packet_eligible (transport_row_factor hK n readRow (guard state)) hS
      (padding height) (size_ok height) terminal charge state parity s t level
      (fun i => clipped n (a i)) (fun j => clipped n (b j))
      (fun _ => clipped_lt height _) (fun _ => clipped_lt height _)
      (fun i => binArg terminal (s i) (a i)) (fun j => binArg terminal (t j) (b j))
      (fun i => CodeEligible terminal (a i))
  have simple := transport_weighted_column (one false (.base (levelMax n - shift)))
    (by norm_num : (0:ℝ) < 0.896) (fun j => baseFactor n (readColumn j) True) (fun _ _ => baseFactor_abs ..)
  have marked := transport_weighted_column (one true (.marked (fun j => markedLevel n (readColumn j) - shift)))
    (by norm_num : (0:ℝ) < 0.74) (fun j => markedFactor n (readColumn j) True) (fun _ _ => markedFactor_abs lp ..)
  have bound := bounded_add simple marked
  simp only [AxisLevel.price,mul_one] at bound
  apply bounded_ext bound
  intro i j
  dsimp only [frontPacket,frontGate,frontLevels,guard,s,t,a,b,AxisLevel.at,prefixMask,middleMask]
  ring

theorem transport_mixed {α β : Type*} {I : Finset α} {J : Finset β}
    {K : α → β → ℂ} {S : ℝ} (hK : Bounded I J K S) (hS : 0 ≤ S)
    {n : ℕ} (height : 1000 ≤ logReference n) (terminal : ℕ → ℤ)
    (readRow : α → ℕ) (readColumn : β → ℕ) (flags : Bool × Bool) (shift : ℕ := 0) :
    let J₀ := ScoreSieveSpatialBudget.comparison (logReference n)
    Bounded I J (fun i j => mixedPacket n terminal flags (readRow i) (readColumn j) shift*K i j)
      (0.896*((J₀+1)^2*J₀^2*S)+0.74*((J₀+1)^2*J₀^2*J₀*S)) := by
  intro J₀
  haveI : NeZero (addrSize n) := ⟨(addrSize_pos height).ne'⟩
  let two := flags.1
  let par := flags.2
  let s (i : α) := prefixWord two (readRow i)
  let h (i : α) := suffixWord two (readRow i)
  let t (j : β) := columnWord n (readColumn j)
  let k := actualKey terminal
  let u (i : α) := bot k (s i)
  let v (i : α) := top k (h i)
  let q (j : β) := top k (t j)
  let w (j : β) := bot k (t j)
  let rk (i : α) := binArg terminal (rowWord (readRow i))
  let ck (j : β) := binArg terminal (t j)
  let colGuard (state : Bool) (c : ℕ) := middleLocal n (columnWord n c) ∧
    «after» (prefixParity state two) (columnWord n c) = par
  have lp : 0 < logReference n := by linarith only [height]
  have one (state : Bool) (level : AxisLevel β) :=
    transport_two_seam_packet (transport_row_factor hK n readRow (mixedLocal n two)) hS
      (padding height) (size_ok height) terminal charge state (prefixParity state two) par s h t level
      (fun i => clipped n (u i)) (fun i => clipped n (v i))
      (fun j => clipped n (q j)) (fun j => clipped n (w j))
      (fun _ => clipped_lt height _) (fun _ => clipped_lt height _)
      (fun _ => clipped_lt height _) (fun _ => clipped_lt height _)
      (fun i => rk i (u i)) (fun i => rk i (v i)) (fun i => rk i (u i))
      (fun j => ck j (q j)) (fun j => ck j (w j)) (fun j => ck j (q j))
      (fun i => CodeEligible terminal (u i)) (fun i => CodeEligible terminal (v i))
  have simple := transport_weighted_column (one false (.base (levelMax n - shift)))
    (by norm_num : (0:ℝ) < 0.896) (fun j => baseFactor n (readColumn j) (colGuard false (readColumn j)))
    (fun _ _ => baseFactor_abs ..)
  have marked := transport_weighted_column (one true (.marked (fun j => markedLevel n (readColumn j) - shift)))
    (by norm_num : (0:ℝ) < 0.74) (fun j => markedFactor n (readColumn j) (colGuard true (readColumn j)))
    (fun _ _ => markedFactor_abs lp ..)
  have bound := bounded_add simple marked
  simp only [AxisLevel.price,mul_one] at bound
  apply bounded_ext bound
  intro i j
  dsimp only [mixedPacket,mixedGate,mixedLevels,colGuard,AxisLevel.at,two,par,s,h,t,k,u,v,q,w,rk,ck]
  ring

theorem transport_crossed {α β : Type*} {I : Finset α} {J : Finset β}
    {K : α → β → ℂ} {S : ℝ} (hK : Bounded I J K S) (hS : 0 ≤ S)
    {n : ℕ} (height : 1000 ≤ logReference n) (terminal : ℕ → ℤ)
    (readRow : α → ℕ) (readColumn : β → ℕ) (shift : ℕ := 0) :
    Bounded I J (fun i j => crossedPacket n terminal (readRow i) (readColumn j) shift*K i j)
      (ScoreSieveSpatialBudget.crossed (ScoreSieveSpatialBudget.comparison (logReference n))*S) :=
  transport_crossed_family (j:=ScoreSieveSpatialBudget.comparison (logReference n)) (padding height).nonneg hS
    (fun p i j => frontPacket n terminal p (readRow i) (readColumn j) shift)
    (fun p i j => emptyPacket n terminal p (readRow i) (readColumn j) shift)
    (fun p i j => mixedPacket n terminal p (readRow i) (readColumn j) shift)
    (fun p => transport_front hK hS height terminal readRow readColumn p shift)
    (fun p => transport_mixed hK hS height terminal readRow readColumn p shift)
    (fun p => by simpa only [ScoreSieveSpatialBudget.below,add_mul,mul_assoc] using
      transport_empty hK hS height terminal readRow readColumn p shift)

#print axioms transport_below
#print axioms transport_crossed

end
end OppermannP2.ScoreSievePhysicalPackets
