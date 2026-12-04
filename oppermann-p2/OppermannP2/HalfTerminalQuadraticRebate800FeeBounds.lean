import OppermannP2.HalfTerminalQuadraticRebate800Budget
import OppermannP2.HalfTerminalQuadraticRebate800FeeWideTail
import OppermannP2.HalfTerminalQuadraticRebate800FeeUnitTail
import OppermannP2.HalfTerminalQuadraticRebate800FeeHead

namespace OppermannP2.HalfTerminalQuadratic.Rebate800FeeData

open Finset LegendreP2.Elementary
open Rebate800Budget (rowLo rowHi trimAt row_bounds)
open CompressedTail (headPrefix headPrefix_congr centeredMarkingWord_head_tail)

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0

private def wide (i : Fin 544) (low : i.val<416) : Fin 416 := ⟨415-i.val,by omega⟩
private def unit (i : Fin 544) (high : ¬i.val<416) : Fin 128 := ⟨543-i.val,by have := i.isLt; omega⟩

def tailRaw (i : Fin 544) (j : ℕ) : ℕ :=
  if h : i.val<416 then Wide.raw (4*(wide i h).val+j) else Unit.raw ((unit i h).val+j)

def tailPrice (i : Fin 544) : ℕ :=
  if h : i.val<416 then Wide.price (wide i h) else Unit.price (unit i h)

def fees (i : Fin 544) (k : ℕ) : ℕ :=
  if k<8193 then Head.tape (Head.panel i) k else up (tailRaw i (k-8193)) (trimAt i)

def charge (i : Fin 544) : ℕ :=
  Head.prices (Head.panel i)+centeredFee 8192 (Head.seams (Head.panel i)) (up (tailRaw i 0) (trimAt i))+
    tailPrice i

private theorem wide_trim_checked : ∀ i : Fin 416,
    trimAt ⟨i.val,i.isLt.trans (by decide)⟩ = 30768-4*(415-i.val) := by decide +kernel

private theorem wide_trim (i : Fin 544) (h : i.val<416) : trimAt i=30768-4*(wide i h).val :=
  wide_trim_checked ⟨i.val,h⟩

private def shiftUnit (i : Fin 128) : Fin 544 :=
  ⟨416+i.val,by have := i.isLt; omega⟩

private theorem unit_trim_checked : ∀ i : Fin 128,
    trimAt (shiftUnit i)=30896-(127-i.val) := by decide +kernel

private theorem unit_trim (i : Fin 544) (h : ¬i.val<416) : trimAt i=30896-(unit i h).val := by
  have inside := i.isLt
  let localRow : Fin 128 := ⟨i.val-416,by omega⟩
  have same : shiftUnit localRow=i := by
    apply Fin.ext
    dsimp [shiftUnit,localRow]
    omega
  have reverse : 127-localRow.val=(unit i h).val := by dsimp [localRow,unit]; omega
  calc
    trimAt i=trimAt (shiftUnit localRow) := congrArg trimAt same.symm
    _=30896-(127-localRow.val) := unit_trim_checked localRow
    _=30896-(unit i h).val := congrArg (30896-·) reverse

private theorem wide_count (i : Fin 544) (h : i.val<416) :
    trimAt i-8193=22575-4*(wide i h).val := by
  rw [wide_trim i h]
  omega

private theorem unit_count (i : Fin 544) (h : ¬i.val<416) :
    trimAt i-8193=22703-(unit i h).val := by
  rw [unit_trim i h]
  omega

private theorem tail_closed (i : Fin 544) : tailRaw i (trimAt i-8193)=0 := by
  by_cases h : i.val<416
  · have shift := (wide i h).isLt
    rw [tailRaw,dite_eq_left h,wide_count i h,show 4*(wide i h).val+(22575-4*(wide i h).val)=22575 by omega]
    simp [Wide.raw]
  · have shift := (unit i h).isLt
    rw [tailRaw,dite_eq_right h,unit_count i h,show (unit i h).val+(22703-(unit i h).val)=22703 by omega]
    simp [Unit.raw]

private theorem trim_live (i : Fin 544) : 8193≤trimAt i := by
  obtain ⟨lower,order,_,_⟩ := row_bounds i
  unfold trimAt
  omega

private theorem tail_cost (i : Fin 544) :
    (∑ j∈range (trimAt i-8193), centeredFee (8193+j)
      (up (tailRaw i j) (trimAt i)) (up (tailRaw i (j+1)) (trimAt i))) ≤ tailPrice i := by
  by_cases h : i.val<416
  · rw [wide_count i h]
    simpa only [tailRaw,tailPrice,dite_eq_left h,wide_trim i h] using Wide.tail_cost (wide i h)
  · rw [unit_count i h]
    simpa only [tailRaw,tailPrice,dite_eq_right h,unit_trim i h,Nat.one_mul] using Unit.tail_cost (unit i h)

theorem centered_le_charge (i : Fin 544) : centeredMarkingWord (trimAt i) (fees i) ≤ charge i := by
  have live := trim_live i
  have closed : fees i (trimAt i)=0 := by
    rw [fees,ite_eq_right (not_lt_of_ge live),tail_closed]
    simp [up,show 0<trimAt i by omega]
  have head : headPrefix (fees i)=headPrefix (Head.tape (Head.panel i)) :=
    headPrefix_congr (fun k before => by simp only [fees,ite_eq_left before])
  let panel : Fin 13 := ⟨Head.panel i,Head.panel_fit i⟩
  have readHead : headPrefix (Head.tape (Head.panel i))=Head.prices (Head.panel i) := Head.head_cost panel
  have left : fees i 8192=Head.seams (Head.panel i) := by
    rw [fees,ite_eq_left (by decide : 8192<8193)]
    exact Head.seam_eq panel
  have tail (j : ℕ) : fees i (8193+j)=up (tailRaw i j) (trimAt i) := by
    simp only [fees,ite_eq_right (by omega : ¬8193+j<8193)]
    rw [show 8193+j-8193=j by omega]
  have right : fees i 8193=up (tailRaw i 0) (trimAt i) := by simpa only [Nat.add_zero] using tail 0
  rw [centeredMarkingWord_head_tail live _ closed,head,readHead,left,right]
  unfold charge
  apply Nat.add_le_add_left
  simpa only [tail,Nat.add_assoc] using tail_cost i

#print axioms centered_le_charge

end OppermannP2.HalfTerminalQuadratic.Rebate800FeeData
