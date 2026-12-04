import OppermannP2.HalfGreavesMixed128Column104

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check104 : check 104 = true := by decide +kernel

private theorem check105 : check 105 = true := by decide +kernel

private theorem check106 : check 106 = true := by decide +kernel

private theorem check107 : check 107 = true := by decide +kernel

private theorem check108 : check 108 = true := by decide +kernel

private theorem check109 : check 109 = true := by decide +kernel

private theorem check110 : check 110 = true := by decide +kernel

private theorem check111 : check 111 = true := by decide +kernel

private theorem column112 : CheckedColumns 104 8 := by
  intro i
  fin_cases i
  · exact check104
  · exact check105
  · exact check106
  · exact check107
  · exact check108
  · exact check109
  · exact check110
  · exact check111

theorem through112 : CheckedColumns 0 112 := @joinColumns 0 104 8 through104 column112

end OppermannP2.HalfGreaves.MixedFamily.Family128
