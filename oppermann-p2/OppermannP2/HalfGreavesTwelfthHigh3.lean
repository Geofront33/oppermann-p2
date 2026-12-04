import OppermannP2.HalfGreavesTwelfthHigh2

namespace OppermannP2.HalfGreaves.Reduced.Twelfth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (261538673746, 40645169627) = (267710364482, 45591222471) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 1664 (0,0) = (267710364482, 45591222471) :=
  @joinHigh rowCost 3968 128 1536 (0,0) (261538673746, 40645169627) (267710364482, 45591222471) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (267710364482, 45591222471) = (273668591014, 50749331671) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 1792 (0,0) = (273668591014, 50749331671) :=
  @joinHigh rowCost 3840 128 1664 (0,0) (267710364482, 45591222471) (273668591014, 50749331671) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (273668591014, 50749331671) = (278702962243, 56111897522) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 1920 (0,0) = (278702962243, 56111897522) :=
  @joinHigh rowCost 3712 128 1792 (0,0) (273668591014, 50749331671) (278702962243, 56111897522) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (278702962243, 56111897522) = (283377791268, 61679092759) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 2048 (0,0) = (283377791268, 61679092759) :=
  @joinHigh rowCost 3584 128 1920 (0,0) (278702962243, 56111897522) (283377791268, 61679092759) throughHigh3712 high3584

end OppermannP2.HalfGreaves.Reduced.Twelfth
