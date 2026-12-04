import OppermannP2.HalfTerminalQuadraticRebate800FeeData

namespace OppermannP2.HalfTerminalQuadratic.Rebate800FeeData.Head

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000

private def words : WordTree := rebate800FeeTape% "head-envelopes.bin", 85709, 8

def tape (t k : ℕ) : ℕ := wordAt words (6593*t+(k-1600))

def panel (i : Fin 544) : ℕ :=
  ((#[151,250,315,358,385,402,412,427,481,512,530,541,544] : Array ℕ).findIdx? (fun stop => i.val<stop)).getD 13

theorem panel_fit : ∀ i : Fin 544, panel i<13 := by decide +kernel

def prices (i : ℕ) : ℕ := (#[427197716405,427424348837,427591798187,427710335940,427785830769,427833866269,427861775296,427881224482,427925790283,427947426822,427960066418,427967903391,427969403526] : Array ℕ)[i]!
def seams (i : ℕ) : ℕ := (#[111586378657,109634850257,108424613361,107650803136,107425820430,107289939918,107206593675,107158283833,107122973718,107059064817,107023100727,107002086514,106989273655] : Array ℕ)[i]!

theorem seam_eq : ∀ i : Fin 13, tape i.val 8192=seams i.val := by decide +kernel

end OppermannP2.HalfTerminalQuadratic.Rebate800FeeData.Head
