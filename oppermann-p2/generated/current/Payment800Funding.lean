import SharedZeroReserve
import LegendreP2.Grid
import LegendreP2.Elementary

/-! The four shared chords use one scale even though the first chord
has 137 steps and the other three have 138. -/

namespace OppermannP2.FiniteFeeChord.Zero800

open LegendreP2
open LegendreP2.Elementary (up)

def paymentLo (i : ℕ) : ℕ := 33536+32*i
def paymentHeight (i : ℕ) : ℕ := 33568+32*i

def feeTicks : ℕ := 10^12
def commonChordWidth : ℕ := 18906
def commonPaymentScale : ℕ := commonChordWidth*feeTicks
def baseAmount : ℕ := 508453862894
def originalCount : ℕ := 5141709
def extraCount : ℕ := 20450873
def retainedCount : ℕ := originalCount+extraCount
def countDivisor : ℕ := 687394
def squareNumerator : ℕ := Grid.Q*(1792+256)
def squareDenominator : ℕ := 5*2^14
def squareMain : ℕ := 219902325556
def squareEnd : ℕ := 1

def zeroSquareWords (height : ℕ) : ℕ :=
  up squareNumerator (squareDenominator*height)+up (2*Grid.Q*height) (2^50*height)

structure ChordBill where
  first : ℕ
  steps : ℕ
  multiplier : ℕ
  headFirst : ℕ
  headLast : ℕ
  variation : ℕ

def bill0 : ChordBill :=
  ⟨0, 137, 138, 14728125165865226532867117326, 16554391763644056613558011319,
    203881683182051307653306⟩
def bill1 : ChordBill :=
  ⟨137, 138, 137, 16554216599955588936828233819, 18433947756253192501352787129,
    203881683215378962465847⟩
def bill2 : ChordBill :=
  ⟨275, 138, 137, 18433846682438853683527880547, 20346631255433931856404436373,
    203881683242711870698912⟩
def bill3 : ChordBill :=
  ⟨413, 138, 137, 20346571080947525503691024645, 22286996941693152412287731288,
    203881683265486163133043⟩

def rowBill (i : ℕ) : ChordBill :=
  if i ≤ 137 then bill0 else if i ≤ 275 then bill1 else if i ≤ 413 then bill2 else bill3

def rawPaymentAmount (b : ChordBill) (tail i : ℕ) : ℕ :=
  (b.first+b.steps-i)*b.headFirst+(i-b.first)*b.headLast+b.steps*(b.variation+tail)

def paymentDebit (b : ChordBill) (tail i : ℕ) : ℕ :=
  up (rawPaymentAmount b tail i) (b.steps*feeTicks*paymentHeight i)+500

def fundedReserve (b : ChordBill) (tail : ℕ → ℕ) (i : ℕ) : ℤ :=
  (commonPaymentScale:ℤ)*
    (((baseAmount:ℤ)-originalCount-squareEnd-1000)*paymentHeight i-squareMain) -
  (b.multiplier:ℤ)*
    (((b.first:ℤ)+b.steps-i)*b.headFirst+((i:ℤ)-b.first)*b.headLast) -
  (commonChordWidth:ℤ)*(b.variation+tail i)

theorem rowBill_live {i : ℕ} (inside : i ≤ 551) :
    (rowBill i).first ≤ i ∧ i ≤ (rowBill i).first+(rowBill i).steps := by
  unfold rowBill
  split_ifs <;> simp only [bill0,bill1,bill2,bill3] <;> omega

theorem rowBill_scale (i : ℕ) :
    0 < (rowBill i).steps ∧ 0 < (rowBill i).multiplier ∧
      (rowBill i).multiplier*(rowBill i).steps=commonChordWidth := by
  unfold rowBill
  split_ifs <;> decide

theorem fundedReserve_curvature {b : ChordBill} {tail : ℕ → ℕ} {error : ℤ} {i : ℕ}
    (low : -(error*(feeTicks:ℤ)) ≤ (tail (i+2):ℤ)-2*(tail (i+1):ℤ)+tail i) :
    fundedReserve b tail (i+2)-2*fundedReserve b tail (i+1)+fundedReserve b tail i ≤
      error*(commonPaymentScale:ℤ) := by
  have bound := mul_le_mul_of_nonneg_left low (show (0:ℤ) ≤ commonChordWidth by positivity)
  unfold fundedReserve paymentHeight at *
  push_cast
  simp only [commonPaymentScale,Nat.cast_mul]
  nlinarith only [bound]

theorem fundedChordInterior {b : ChordBill} {tail : ℕ → ℕ} {error first last target : ℤ}
    (stepsPositive : 0 < b.steps) (errorPositive : 0 < error)
    (curvature : ∀ j, b.first ≤ j → j+2 ≤ b.first+b.steps →
      -(error*(feeTicks:ℤ)) ≤ (tail (j+2):ℤ)-2*(tail (j+1):ℤ)+tail j)
    (start : first*(commonPaymentScale:ℤ) ≤ fundedReserve b tail b.first)
    (finish : last*(commonPaymentScale:ℤ) ≤ fundedReserve b tail (b.first+b.steps))
    (tested : (2*(last-first)-error*(b.steps:ℤ)^2)^2 ≤
      4*(error*b.steps)*(2*b.steps*first-2*b.steps*target))
    {i : ℕ} (lo : b.first ≤ i) (hi : i ≤ b.first+b.steps) :
    target*(commonPaymentScale:ℤ) ≤ fundedReserve b tail i := by
  let shifted : ℕ→ℤ := fun j=>fundedReserve b tail (b.first+j)
  let scale : ℤ := commonPaymentScale
  have scalePositive : 0 < scale := by decide
  have address : b.first+(i-b.first)=i := by omega
  have lower := reserve_lower_bound (reserve:=shifted) (D:=b.steps) (i:=i-b.first)
    (error:=error*scale) (first:=first*scale) (last:=last*scale) (target:=target*scale)
    (mul_pos errorPositive scalePositive) stepsPositive
    (fun j inside => by
      simpa only [shifted,scale,Nat.add_assoc] using
        fundedReserve_curvature (b:=b) (curvature (b.first+j) (by omega) (by omega)))
    (by simpa only [shifted,scale,Nat.add_zero] using start) finish
    (by
      have bound := mul_le_mul_of_nonneg_right tested (sq_nonneg scale)
      nlinarith only [bound]) (by omega)
  simpa only [shifted,scale,address] using lower

theorem fundedChordRight {b : ChordBill} {tail : ℕ → ℕ} {error first last target : ℤ}
    (stepsPositive : 0 < b.steps) (errorNonnegative : 0 ≤ error)
    (curvature : ∀ j, b.first ≤ j → j+2 ≤ b.first+b.steps →
      -(error*(feeTicks:ℤ)) ≤ (tail (j+2):ℤ)-2*(tail (j+1):ℤ)+tail j)
    (start : first*(commonPaymentScale:ℤ) ≤ fundedReserve b tail b.first)
    (finish : last*(commonPaymentScale:ℤ) ≤ fundedReserve b tail (b.first+b.steps))
    (slope : error*(b.steps:ℤ)^2 ≤ 2*(first-last)) (paid : target ≤ last)
    {i : ℕ} (lo : b.first ≤ i) (hi : i ≤ b.first+b.steps) :
    target*(commonPaymentScale:ℤ) ≤ fundedReserve b tail i := by
  let scale : ℤ := commonPaymentScale
  let localIndex := i-b.first
  let shifted : ℕ→ℤ := fun j=>fundedReserve b tail (b.first+j)
  have scalePositive : 0 < scale := by decide
  have address : b.first+localIndex=i := by unfold localIndex; omega
  have order : localIndex ≤ b.steps := by unfold localIndex; omega
  have chord := upper_chord (D:=b.steps) (i:=localIndex) (f:=fun j=>-shifted j) (error:=error*scale)
    (fun j live => by
      have bound := fundedReserve_curvature (b:=b) (curvature (b.first+j) (by omega) (by omega))
      dsimp only [shifted,scale]
      simp only [Nat.add_assoc] at bound
      nlinarith only [bound]) order
  have endpointLeft : first*scale ≤ shifted 0 := by simpa only [shifted,scale,Nat.add_zero] using start
  have endpointRight : last*scale ≤ shifted b.steps := finish
  have remaining : 0 ≤ (b.steps:ℤ)-localIndex := by omega
  have partialOrder : (localIndex:ℤ) ≤ b.steps := by exact_mod_cast order
  have derivativeNonnegative : 0 ≤ 2*(first-last)-error*(b.steps:ℤ)*localIndex := by
    have drift := mul_le_mul_of_nonneg_left partialOrder
      (mul_nonneg errorNonnegative (by positivity : 0 ≤ (b.steps:ℤ)))
    nlinarith only [drift,slope]
  have correction := mul_nonneg remaining (mul_nonneg derivativeNonnegative scalePositive.le)
  have leftCredit := mul_le_mul_of_nonneg_left endpointLeft
    (by positivity : 0 ≤ 2*((b.steps:ℤ)-localIndex))
  have rightCredit := mul_le_mul_of_nonneg_left endpointRight
    (by positivity : 0 ≤ 2*(localIndex:ℤ))
  have paidLast : 2*(b.steps:ℤ)*(last*scale) ≤ 2*(b.steps:ℤ)*shifted localIndex := by
    nlinarith only [chord,correction,leftCredit,rightCredit]
  have result := (mul_le_mul_of_nonneg_right paid scalePositive.le).trans
    (le_of_mul_le_mul_left paidLast (by positivity : 0 < 2*(b.steps:ℤ)))
  simpa only [shifted,scale,address] using result

private theorem scaledCeiling {num factor divisor amount : ℕ} (positive : 0 < factor)
    (paid : num ≤ factor*amount) :
    up num (factor*divisor)*divisor ≤ amount+divisor := by
  apply (Nat.mul_le_mul_left_iff positive).mp
  calc
    _ = up num (factor*divisor)*(factor*divisor) := by ac_rfl
    _ ≤ num+factor*divisor-1 := Nat.div_mul_le_self _ _
    _ ≤ factor*amount+factor*divisor := by omega
    _ = _ := by rw [Nat.mul_add]

theorem paymentRoomOfReserve {b : ChordBill} {tail : ℕ → ℕ} {i additional : ℕ}
    (lo : b.first ≤ i) (hi : i ≤ b.first+b.steps)
    (stepsPositive : 0 < b.steps) (_multPositive : 0 < b.multiplier)
    (scaleEq : b.multiplier*b.steps=commonChordWidth)
    (room : (additional:ℤ)*paymentHeight i*commonPaymentScale ≤ fundedReserve b tail i) :
    paymentDebit b (tail i) i+zeroSquareWords (paymentHeight i)+(originalCount+additional) ≤ baseAmount := by
  let height := paymentHeight i
  let amount := rawPaymentAmount b (tail i) i
  let denom := b.steps*feeTicks*height
  have heightPositive : 0 < height := by unfold height paymentHeight; omega
  have denominatorPositive : 0 < denom := Nat.mul_pos (Nat.mul_pos stepsPositive (by decide)) heightPositive
  have commonPositive : 0 < commonPaymentScale := by decide
  have normDenom : b.multiplier*denom=commonPaymentScale*height := by
    simp only [denom,Nat.mul_assoc,←scaleEq,commonPaymentScale]
  have debitBound : paymentDebit b (tail i) i*denom ≤ amount+501*denom := by
    unfold paymentDebit
    change (up amount denom+500)*denom ≤ amount+501*denom
    rw [Nat.add_mul]
    have rounded := Nat.div_mul_le_self (amount+denom-1) denom
    change up amount denom*denom ≤ _ at rounded
    omega
  have scaledDebit : paymentDebit b (tail i) i*(commonPaymentScale*height) ≤
      b.multiplier*amount+501*(commonPaymentScale*height) := by
    calc
      _ = b.multiplier*(paymentDebit b (tail i) i*denom) := by rw [←normDenom]; ac_rfl
      _ ≤ b.multiplier*(amount+501*denom) := Nat.mul_le_mul_left _ debitBound
      _ = _ := by
        rw [Nat.mul_add,←normDenom]
        ac_rfl
  have sqMain :
      up squareNumerator (squareDenominator*height)*height ≤ squareMain+height :=
    scaledCeiling (by decide) (by decide +kernel)
  have sqEnd :
      up (2*Grid.Q*height) (2^50*height)*height ≤ squareEnd*height+height := by
    apply scaledCeiling (by decide : 0 < (2:ℕ)^50)
    have basic : 2*Grid.Q ≤ 2^50*squareEnd := by decide
    exact (Nat.mul_le_mul_right height basic).trans_eq (Nat.mul_assoc _ _ _)
  have sqBound : zeroSquareWords height*(commonPaymentScale*height) ≤
      commonPaymentScale*(squareMain+squareEnd*height+2*height) := by
    calc
      _ = commonPaymentScale*(up squareNumerator (squareDenominator*height)*height+
          up (2*Grid.Q*height) (2^50*height)*height) := by
        unfold zeroSquareWords
        ring
      _ ≤ commonPaymentScale*((squareMain+height)+(squareEnd*height+height)) :=
        Nat.mul_le_mul_left _ (add_le_add sqMain sqEnd)
      _ = _ := by ring
  have scaledAmount : (b.multiplier:ℤ)*(amount:ℤ) =
      (b.multiplier:ℤ)*
      (((b.first:ℤ)+b.steps-i)*b.headFirst+((i:ℤ)-b.first)*b.headLast) +
      (commonChordWidth:ℤ)*(b.variation+tail i) := by
    unfold amount rawPaymentAmount
    push_cast [Nat.cast_sub lo,Nat.cast_sub hi]
    rw [mul_add]
    congr 1
    rw [←mul_assoc,←Nat.cast_mul,scaleEq]
  have rawRoom : b.multiplier*amount+commonPaymentScale*
      ((originalCount+additional+squareEnd+1000)*height+squareMain) ≤
        commonPaymentScale*(baseAmount*height) := by
    have real : (b.multiplier:ℤ)*(amount:ℤ)+(commonPaymentScale:ℤ)*
        (((originalCount:ℤ)+additional+squareEnd+1000)*height+squareMain) ≤
          (commonPaymentScale:ℤ)*(baseAmount*height) := by
      rw [scaledAmount]
      unfold fundedReserve at room
      unfold height
      linarith only [room]
    exact_mod_cast real
  apply (Nat.mul_le_mul_right_iff (Nat.mul_pos commonPositive heightPositive)).mp
  calc
    _ = paymentDebit b (tail i) i*(commonPaymentScale*height)+
          zeroSquareWords height*(commonPaymentScale*height)+
            (originalCount+additional)*(commonPaymentScale*height) := by
      unfold height
      ring
    _ ≤ (b.multiplier*amount+501*(commonPaymentScale*height))+
          commonPaymentScale*(squareMain+squareEnd*height+2*height)+
            (originalCount+additional)*(commonPaymentScale*height) :=
      add_le_add (add_le_add scaledDebit sqBound) le_rfl
    _ ≤ b.multiplier*amount+commonPaymentScale*
        ((originalCount+additional+squareEnd+1000)*height+squareMain) := by
      ring_nf
      omega
    _ ≤ _ := by simpa only [Nat.mul_left_comm,Nat.mul_assoc] using rawRoom

theorem checkedRoom800 {tail : ℕ → ℕ}
    (curvature0 : ∀ j, j+2 ≤ 137 → -(2706950365*(feeTicks:ℤ)) ≤
      (tail (j+2):ℤ)-2*(tail (j+1):ℤ)+tail j)
    (curvature1 : ∀ j, 137 ≤ j → j+2 ≤ 275 → -(2189547582*(feeTicks:ℤ)) ≤
      (tail (j+2):ℤ)-2*(tail (j+1):ℤ)+tail j)
    (curvature2 : ∀ j, 275 ≤ j → j+2 ≤ 413 → -(1799976137*(feeTicks:ℤ)) ≤
      (tail (j+2):ℤ)-2*(tail (j+1):ℤ)+tail j)
    (curvature3 : ∀ j, 413 ≤ j → j+2 ≤ 551 → -(1508511915*(feeTicks:ℤ)) ≤
      (tail (j+2):ℤ)-2*(tail (j+1):ℤ)+tail j)
    (at0 : tail 0 ≤ 2256537973480921480089862419)
    (at137 : tail 137 ≤ 2681672730679178494642503184)
    (at275 : tail 275 ≤ 3068308382174662748447097404)
    (at413 : tail 413 ≤ 3420596237926675074849620558)
    (at551 : tail 551 ≤ 3744106641527165958630719670)
    {i : ℕ} (inside : i ≤ 551) :
    paymentDebit (rowBill i) (tail i) i+zeroSquareWords (paymentHeight i)+retainedCount ≤ baseAmount := by
  have reserve := combined_reserve_through_800
    (r0:=fundedReserve bill0 tail) (r1:=fundedReserve bill1 tail)
    (r2:=fundedReserve bill2 tail) (r3:=fundedReserve bill3 tail)
    (scale:=(commonPaymentScale:ℤ)) (by decide)
    (fun j live=>fundedReserve_curvature (curvature0 j live))
    (fun j left right=>fundedReserve_curvature (curvature1 j left right))
    (fun j left right=>fundedReserve_curvature (curvature2 j left right))
    (fun j left right=>fundedReserve_curvature (curvature3 j left right)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ inside
  · obtain ⟨lo,hi⟩ := rowBill_live inside
    obtain ⟨positive,mult,scale⟩ := rowBill_scale i
    apply paymentRoomOfReserve (additional:=extraCount) lo hi positive mult scale
    have pick : fundedReserve (rowBill i) tail i=
        (if i ≤ 137 then fundedReserve bill0 tail i
          else if i ≤ 275 then fundedReserve bill1 tail i
          else if i ≤ 413 then fundedReserve bill2 tail i else fundedReserve bill3 tail i) := by
      unfold rowBill
      split_ifs <;> rfl
    rw [pick]
    change (20450873:ℤ)*(33568+32*(i:ℤ))*commonPaymentScale ≤ _
    exact reserve
  all_goals
    first
      | have bound : (tail 0:ℤ) ≤ 2256537973480921480089862419 := by exact_mod_cast at0
        norm_num [fundedReserve,bill0,commonPaymentScale,commonChordWidth,feeTicks,
          baseAmount,originalCount,squareEnd,squareMain,paymentHeight]
        linarith only [bound]
      | have bound : (tail 137:ℤ) ≤ 2681672730679178494642503184 := by exact_mod_cast at137
        norm_num [fundedReserve,bill0,bill1,commonPaymentScale,commonChordWidth,feeTicks,
          baseAmount,originalCount,squareEnd,squareMain,paymentHeight]
        linarith only [bound]
      | have bound : (tail 275:ℤ) ≤ 3068308382174662748447097404 := by exact_mod_cast at275
        norm_num [fundedReserve,bill1,bill2,commonPaymentScale,commonChordWidth,feeTicks,
          baseAmount,originalCount,squareEnd,squareMain,paymentHeight]
        linarith only [bound]
      | have bound : (tail 413:ℤ) ≤ 3420596237926675074849620558 := by exact_mod_cast at413
        norm_num [fundedReserve,bill2,bill3,commonPaymentScale,commonChordWidth,feeTicks,
          baseAmount,originalCount,squareEnd,squareMain,paymentHeight]
        linarith only [bound]
      | have bound : (tail 551:ℤ) ≤ 3744106641527165958630719670 := by exact_mod_cast at551
        norm_num [fundedReserve,bill3,commonPaymentScale,commonChordWidth,feeTicks,
          baseAmount,originalCount,squareEnd,squareMain,paymentHeight]
        linarith only [bound]

#print axioms checkedRoom800

end OppermannP2.FiniteFeeChord.Zero800
