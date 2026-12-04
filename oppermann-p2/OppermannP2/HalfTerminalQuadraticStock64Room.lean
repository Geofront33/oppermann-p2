import OppermannP2.HalfTerminalQuadraticExtendedCover

/-! Check the stock-continuation ledger on the same 99 score rows. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open HalfJoint
open private cachedBase cachedBase_eq from OppermannP2.HalfTerminalQuadraticRebate800WideGeometry

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

private def words : Array ℕ := #[
  553583012028, 553614706777, 553645423851, 553662411702, 553690371956,
  553717371694, 553743436449, 553755990885, 553779379822, 553801139931,
  553821349402, 553840666094, 553856937603, 553875247678, 553892205075,
  553909322569, 553925571836, 553953182031, 553968510037, 553982983132,
  553996605968, 554009378650, 554021309117, 554044291488, 554054438285,
  554063744111, 554084293129, 554092240231, 554100734730, 554120379496,
  554128074702, 554134960717, 554152889025, 554158937801, 554176013360,
  554181232270, 554185484145, 554200242501, 554203201682, 554217060198,
  554219597323, 554233307973, 554246997582, 554248973467, 554261834113,
  554263008585, 554275043720, 554275422755, 554286281713, 554297106675,
  554296042649, 554306399519, 554316768789, 554315555623, 554325123225,
  554334676458, 554332675616, 554341422820, 554349819489, 554346588413,
  554354493440, 554362425958, 554370351945, 554366783591, 554373909193,
  554380979353, 554387851705, 554383306337, 554389630000, 554395947031,
  554402267710, 554396884473, 554402379085, 554407896207, 554413417305,
  554418824429, 554412842745, 554417567495, 554422288251, 554427012395,
  554431727639, 554436438768, 554441152906, 554434375390, 554438150215,
  554441981291, 554445899033, 554449818120, 554453739304, 554457656687,
  554450139724, 554453162513, 554456299651, 554459427666, 554462557187,
  554465616006, 554468700747, 554471827849, 554474895426]

def debit (i : Fin 99) : ℕ := words[i.val]!

private theorem checked : ∀ i : Fin 99,
    debit i + squareWord (rowAt i).hi + 3769644 ≤
      grossWord (cachedBase (rowAt i).lo) (rowAt i).hi ((rowAt i).hi-400) := by
  decide +kernel

theorem reserve (i : Fin 99) :
    debit i + squareWord (rowAt i).hi + 3769644 ≤
      grossWord (baseWord (rowAt i).lo) (rowAt i).hi ((rowAt i).hi-400) := by
  simpa only [cachedBase_eq] using checked i

theorem room (i : Fin 99) :
    debit i + squareWord (rowAt i).hi <
      grossWord (baseWord (rowAt i).lo) (rowAt i).hi ((rowAt i).hi-400) :=
  (Nat.lt_add_of_pos_right (by decide : 0 < 3769644)).trans_le (reserve i)

theorem minimum_attained :
    debit 82 + squareWord (rowAt 82).hi + 3769644 =
      grossWord (baseWord (rowAt 82).lo) (rowAt 82).hi ((rowAt 82).hi-400) := by
  rw [←cachedBase_eq]
  decide +kernel

#print axioms reserve
#print axioms minimum_attained

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
