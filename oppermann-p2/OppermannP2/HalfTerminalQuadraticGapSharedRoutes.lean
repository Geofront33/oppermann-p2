import OppermannP2.HalfTerminalQuadraticGap
import OppermannP2.HalfTerminalQuadraticSharedMomentVerified

/-! A physical quote at one address supplies the common tail of every width-four row. -/

namespace OppermannP2.HalfTerminalQuadratic.BridgeTail

open LegendreP2.Elementary (up)

def tailScore (i : Fin 327) (j : ℕ) : ℕ := 9236+4*i.val+j

def tailOffset (j : ℕ) : ℕ := (13269+j)%2

def tailAddress (j : ℕ) : ℕ := 13269+j+tailOffset j

def tailSpan (j : ℕ) : ℕ := 4+tailOffset j

def tailFee (i : Fin 327) (j : ℕ) : ℕ := up (raw j) (Gap.rowHi i-472)

theorem tailScore_domain {i : Fin 327} {j : ℕ} (before : j<19800) :
    1600≤tailScore i j ∧ tailScore i j<Gap.rowHi i-472 := by
  unfold tailScore Gap.rowHi
  omega

theorem tailAddress_domain {j : ℕ} (before : j<19800) :
    2 ∣ tailAddress j ∧ tailAddress j≤terminalHigh := by
  unfold tailAddress tailOffset terminalHigh
  omega

theorem tail_request_geometry (i : Fin 327) (j fee : ℕ) :
    let req := Gap.request i (tailScore i j) fee
    req.address=tailAddress j ∧ req.span=tailSpan j ∧ req.offset=tailOffset j := by
  have limit := i.isLt
  unfold Gap.request tailScore tailAddress tailSpan tailOffset ReadRequest.address ReadRequest.span
    feeAddress Gap.rowLo Gap.rowHi
  dsimp only
  omega

theorem rounded_tail_of_shared_read {saved : TerminalWords} {i : Fin 327} {j : ℕ}
    (checked : rawOffer saved (tailAddress j) (tailSpan j) ≤ (raw j:ℤ)) :
    roundedOffer saved (Gap.rowLo i) (Gap.rowHi i) (tailScore i j) (tailOffset j) ≤ tailFee i j := by
  let r := Gap.request i (tailScore i j) (tailFee i j)
  have room : 472<r.hi := by
    change 472<Gap.rowHi i
    unfold Gap.rowHi
    omega
  obtain ⟨address,span,offset⟩ := tail_request_geometry i j (tailFee i j)
  have quote := (r.rounded_le_iff saved room).mpr
  have actual : (rawOffer saved r.address r.span).toNat≤raw j := by
    rw [address,span]
    omega
  have height : 0<Gap.rowHi i-472 := by unfold Gap.rowHi; omega
  have rounded : raw j≤(Gap.rowHi i-472)*tailFee i j :=
    (ceilDiv_le_iff_le_mul height).mp le_rfl
  have limit : (rawOffer saved r.address r.span).toNat≤r.cap := actual.trans rounded
  have result := quote limit
  change roundedOffer saved (Gap.rowLo i) (Gap.rowHi i) (tailScore i j) r.offset ≤ tailFee i j at result
  rwa [offset] at result

#print axioms tail_request_geometry
#print axioms rounded_tail_of_shared_read

end OppermannP2.HalfTerminalQuadratic.BridgeTail
