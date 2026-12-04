import OppermannP2.HalfTerminalQuadraticRebate800WideStages
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch198To230
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch230To262
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch262To294
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch294To326

namespace OppermannP2.HalfTerminalQuadratic.Rebate800WideRows.Batch198To326
open Rebate800StageReads (routing_checked)
set_option Elab.async false
set_option maxRecDepth 55000
set_option maxHeartbeats 3000000

private theorem replay198 : WideCertifiedBlock 25000 198 200
    Rebate800OrdinaryBoundary198.packed Rebate800OrdinaryScanReads198To200.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads198To200.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay200 : WideCertifiedBlock 25000 200 202
    Rebate800OrdinaryScanReads198To200.packed Rebate800OrdinaryScanReads200To202.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads200To202.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay202 : WideCertifiedBlock 25000 202 204
    Rebate800OrdinaryScanReads200To202.packed Rebate800OrdinaryScanReads202To204.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads202To204.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay204 : WideCertifiedBlock 25000 204 206
    Rebate800OrdinaryScanReads202To204.packed Rebate800OrdinaryScanReads204To206.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads204To206.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay206 : WideCertifiedBlock 25000 206 208
    Rebate800OrdinaryScanReads204To206.packed Rebate800OrdinaryScanReads206To208.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads206To208.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay208 : WideCertifiedBlock 25000 208 210
    Rebate800OrdinaryScanReads206To208.packed Rebate800OrdinaryScanReads208To210.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads208To210.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay210 : WideCertifiedBlock 25000 210 212
    Rebate800OrdinaryScanReads208To210.packed Rebate800OrdinaryScanReads210To212.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads210To212.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay212 : WideCertifiedBlock 25000 212 214
    Rebate800OrdinaryScanReads210To212.packed Rebate800OrdinaryScanReads212To214.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads212To214.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay214 : WideCertifiedBlock 25000 214 216
    Rebate800OrdinaryScanReads212To214.packed Rebate800OrdinaryScanReads214To216.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads214To216.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay216 : WideCertifiedBlock 25000 216 218
    Rebate800OrdinaryScanReads214To216.packed Rebate800OrdinaryScanReads216To218.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads216To218.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay218 : WideCertifiedBlock 25000 218 220
    Rebate800OrdinaryScanReads216To218.packed Rebate800OrdinaryScanReads218To220.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads218To220.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay220 : WideCertifiedBlock 25000 220 222
    Rebate800OrdinaryScanReads218To220.packed Rebate800OrdinaryScanReads220To222.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads220To222.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay222 : WideCertifiedBlock 25000 222 224
    Rebate800OrdinaryScanReads220To222.packed Rebate800OrdinaryScanReads222To224.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads222To224.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay224 : WideCertifiedBlock 25000 224 226
    Rebate800OrdinaryScanReads222To224.packed Rebate800OrdinaryScanReads224To226.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads224To226.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay226 : WideCertifiedBlock 25000 226 228
    Rebate800OrdinaryScanReads224To226.packed Rebate800OrdinaryScanReads226To228.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads226To228.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay228 : WideCertifiedBlock 25000 228 230
    Rebate800OrdinaryScanReads226To228.packed Rebate800OrdinaryScanReads228To230.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads228To230.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay230 : WideCertifiedBlock 25000 230 232
    Rebate800OrdinaryBoundary230.packed Rebate800OrdinaryScanReads230To232.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads230To232.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay232 : WideCertifiedBlock 25000 232 234
    Rebate800OrdinaryScanReads230To232.packed Rebate800OrdinaryScanReads232To234.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads232To234.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay234 : WideCertifiedBlock 25000 234 236
    Rebate800OrdinaryScanReads232To234.packed Rebate800OrdinaryScanReads234To236.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads234To236.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay236 : WideCertifiedBlock 25000 236 238
    Rebate800OrdinaryScanReads234To236.packed Rebate800OrdinaryScanReads236To238.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads236To238.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay238 : WideCertifiedBlock 25000 238 240
    Rebate800OrdinaryScanReads236To238.packed Rebate800OrdinaryScanReads238To240.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads238To240.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay240 : WideCertifiedBlock 25000 240 242
    Rebate800OrdinaryScanReads238To240.packed Rebate800OrdinaryScanReads240To242.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads240To242.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay242 : WideCertifiedBlock 25000 242 244
    Rebate800OrdinaryScanReads240To242.packed Rebate800OrdinaryScanReads242To244.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads242To244.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay244 : WideCertifiedBlock 25000 244 246
    Rebate800OrdinaryScanReads242To244.packed Rebate800OrdinaryScanReads244To246.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads244To246.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay246 : WideCertifiedBlock 25000 246 248
    Rebate800OrdinaryScanReads244To246.packed Rebate800OrdinaryScanReads246To248.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads246To248.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay248 : WideCertifiedBlock 25000 248 250
    Rebate800OrdinaryScanReads246To248.packed Rebate800OrdinaryScanReads248To250.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads248To250.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay250 : WideCertifiedBlock 25000 250 252
    Rebate800OrdinaryScanReads248To250.packed Rebate800OrdinaryScanReads250To252.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads250To252.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay252 : WideCertifiedBlock 25000 252 254
    Rebate800OrdinaryScanReads250To252.packed Rebate800OrdinaryScanReads252To254.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads252To254.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay254 : WideCertifiedBlock 25000 254 256
    Rebate800OrdinaryScanReads252To254.packed Rebate800OrdinaryScanReads254To256.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads254To256.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay256 : WideCertifiedBlock 25000 256 258
    Rebate800OrdinaryScanReads254To256.packed Rebate800OrdinaryScanReads256To258.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads256To258.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay258 : WideCertifiedBlock 25000 258 260
    Rebate800OrdinaryScanReads256To258.packed Rebate800OrdinaryScanReads258To260.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads258To260.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay260 : WideCertifiedBlock 25000 260 262
    Rebate800OrdinaryScanReads258To260.packed Rebate800OrdinaryScanReads260To262.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads260To262.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay262 : WideCertifiedBlock 25000 262 264
    Rebate800OrdinaryBoundary262.packed Rebate800OrdinaryScanReads262To264.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads262To264.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay264 : WideCertifiedBlock 25000 264 266
    Rebate800OrdinaryScanReads262To264.packed Rebate800OrdinaryScanReads264To266.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads264To266.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay266 : WideCertifiedBlock 25000 266 268
    Rebate800OrdinaryScanReads264To266.packed Rebate800OrdinaryScanReads266To268.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads266To268.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay268 : WideCertifiedBlock 25000 268 270
    Rebate800OrdinaryScanReads266To268.packed Rebate800OrdinaryScanReads268To270.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads268To270.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay270 : WideCertifiedBlock 25000 270 272
    Rebate800OrdinaryScanReads268To270.packed Rebate800OrdinaryScanReads270To272.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads270To272.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay272 : WideCertifiedBlock 25000 272 274
    Rebate800OrdinaryScanReads270To272.packed Rebate800OrdinaryScanReads272To274.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads272To274.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay274 : WideCertifiedBlock 25000 274 276
    Rebate800OrdinaryScanReads272To274.packed Rebate800OrdinaryScanReads274To276.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads274To276.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay276 : WideCertifiedBlock 25000 276 278
    Rebate800OrdinaryScanReads274To276.packed Rebate800OrdinaryScanReads276To278.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads276To278.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay278 : WideCertifiedBlock 25000 278 280
    Rebate800OrdinaryScanReads276To278.packed Rebate800OrdinaryScanReads278To280.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads278To280.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay280 : WideCertifiedBlock 25000 280 282
    Rebate800OrdinaryScanReads278To280.packed Rebate800OrdinaryScanReads280To282.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads280To282.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay282 : WideCertifiedBlock 25000 282 284
    Rebate800OrdinaryScanReads280To282.packed Rebate800OrdinaryScanReads282To284.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads282To284.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay284 : WideCertifiedBlock 25000 284 286
    Rebate800OrdinaryScanReads282To284.packed Rebate800OrdinaryScanReads284To286.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads284To286.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay286 : WideCertifiedBlock 25000 286 288
    Rebate800OrdinaryScanReads284To286.packed Rebate800OrdinaryScanReads286To288.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads286To288.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay288 : WideCertifiedBlock 25000 288 290
    Rebate800OrdinaryScanReads286To288.packed Rebate800OrdinaryScanReads288To290.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads288To290.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay290 : WideCertifiedBlock 25000 290 292
    Rebate800OrdinaryScanReads288To290.packed Rebate800OrdinaryScanReads290To292.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads290To292.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay292 : WideCertifiedBlock 25000 292 294
    Rebate800OrdinaryScanReads290To292.packed Rebate800OrdinaryScanReads292To294.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads292To294.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay294 : WideCertifiedBlock 25000 294 296
    Rebate800OrdinaryBoundary294.packed Rebate800OrdinaryScanReads294To296.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads294To296.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay296 : WideCertifiedBlock 25000 296 298
    Rebate800OrdinaryScanReads294To296.packed Rebate800OrdinaryScanReads296To298.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads296To298.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay298 : WideCertifiedBlock 25000 298 300
    Rebate800OrdinaryScanReads296To298.packed Rebate800OrdinaryScanReads298To300.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads298To300.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay300 : WideCertifiedBlock 25000 300 302
    Rebate800OrdinaryScanReads298To300.packed Rebate800OrdinaryScanReads300To302.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads300To302.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay302 : WideCertifiedBlock 25000 302 304
    Rebate800OrdinaryScanReads300To302.packed Rebate800OrdinaryScanReads302To304.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads302To304.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay304 : WideCertifiedBlock 25000 304 306
    Rebate800OrdinaryScanReads302To304.packed Rebate800OrdinaryScanReads304To306.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads304To306.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay306 : WideCertifiedBlock 25000 306 308
    Rebate800OrdinaryScanReads304To306.packed Rebate800OrdinaryScanReads306To308.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads306To308.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay308 : WideCertifiedBlock 25000 308 310
    Rebate800OrdinaryScanReads306To308.packed Rebate800OrdinaryScanReads308To310.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads308To310.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay310 : WideCertifiedBlock 25000 310 312
    Rebate800OrdinaryScanReads308To310.packed Rebate800OrdinaryScanReads310To312.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads310To312.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay312 : WideCertifiedBlock 25000 312 314
    Rebate800OrdinaryScanReads310To312.packed Rebate800OrdinaryScanReads312To314.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads312To314.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay314 : WideCertifiedBlock 25000 314 316
    Rebate800OrdinaryScanReads312To314.packed Rebate800OrdinaryScanReads314To316.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads314To316.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay316 : WideCertifiedBlock 25000 316 318
    Rebate800OrdinaryScanReads314To316.packed Rebate800OrdinaryScanReads316To318.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads316To318.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay318 : WideCertifiedBlock 25000 318 320
    Rebate800OrdinaryScanReads316To318.packed Rebate800OrdinaryScanReads318To320.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads318To320.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay320 : WideCertifiedBlock 25000 320 322
    Rebate800OrdinaryScanReads318To320.packed Rebate800OrdinaryScanReads320To322.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads320To322.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay322 : WideCertifiedBlock 25000 322 324
    Rebate800OrdinaryScanReads320To322.packed Rebate800OrdinaryScanReads322To324.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads322To324.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay324 : WideCertifiedBlock 25000 324 326
    Rebate800OrdinaryScanReads322To324.packed Rebate800OrdinaryScanReads324To326.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads324To326.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

theorem replay : WideCertifiedBlock 25000 198 326
    Rebate800OrdinaryBoundary198.packed Rebate800OrdinaryScanReads324To326.packed :=
  replay198 |>.append replay200 |>.append replay202 |>.append replay204 |>.append replay206 |>.append replay208 |>.append replay210 |>.append replay212 |>.append replay214 |>.append replay216 |>.append replay218 |>.append replay220 |>.append replay222 |>.append replay224 |>.append replay226 |>.append replay228 |>.append replay230 |>.append replay232 |>.append replay234 |>.append replay236 |>.append replay238 |>.append replay240 |>.append replay242 |>.append replay244 |>.append replay246 |>.append replay248 |>.append replay250 |>.append replay252 |>.append replay254 |>.append replay256 |>.append replay258 |>.append replay260 |>.append replay262 |>.append replay264 |>.append replay266 |>.append replay268 |>.append replay270 |>.append replay272 |>.append replay274 |>.append replay276 |>.append replay278 |>.append replay280 |>.append replay282 |>.append replay284 |>.append replay286 |>.append replay288 |>.append replay290 |>.append replay292 |>.append replay294 |>.append replay296 |>.append replay298 |>.append replay300 |>.append replay302 |>.append replay304 |>.append replay306 |>.append replay308 |>.append replay310 |>.append replay312 |>.append replay314 |>.append replay316 |>.append replay318 |>.append replay320 |>.append replay322 |>.append replay324

end OppermannP2.HalfTerminalQuadratic.Rebate800WideRows.Batch198To326
