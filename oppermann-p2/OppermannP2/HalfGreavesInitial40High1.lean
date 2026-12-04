import OppermannP2.HalfGreavesInitial40High0

namespace OppermannP2.HalfGreaves.Reduced.Initial40

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (307711777596, 24357315117) = (330126575203, 33539776036) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 640 (0,0) = (330126575203, 33539776036) :=
  @joinHigh rowCost 1664 128 512 (0,0) (307711777596, 24357315117) (330126575203, 33539776036) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (330126575203, 33539776036) = (356437448128, 43482398280) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 768 (0,0) = (356437448128, 43482398280) :=
  @joinHigh rowCost 1536 128 640 (0,0) (330126575203, 33539776036) (356437448128, 43482398280) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (356437448128, 43482398280) = (369213774073, 54237067653) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 896 (0,0) = (369213774073, 54237067653) :=
  @joinHigh rowCost 1408 128 768 (0,0) (356437448128, 43482398280) (369213774073, 54237067653) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (369213774073, 54237067653) = (386813858958, 65892048377) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 1024 (0,0) = (386813858958, 65892048377) :=
  @joinHigh rowCost 1280 128 896 (0,0) (369213774073, 54237067653) (386813858958, 65892048377) throughHigh1408 high1280

end OppermannP2.HalfGreaves.Reduced.Initial40
