import OppermannP2.HalfTerminalQuadraticRebate800WideStages
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch1216To1217
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch1217To1224
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch1224To1256
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch1256To1288

namespace OppermannP2.HalfTerminalQuadratic.Rebate800WideRows.Batch1216To1288
open Rebate800StageReads (routing_checked)
set_option Elab.async false
set_option maxRecDepth 55000
set_option maxHeartbeats 3000000

private theorem replay1216 : WideCertifiedBlock 25000 1216 1217
    Rebate800OrdinaryBoundary1216.packed Rebate800OrdinaryScanReads1216To1217.packed := by
  apply reuse_mixed_scan Rebate800OrdinaryScanReads1216To1217.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1217 : WideCertifiedBlock 25000 1217 1219
    Rebate800OrdinaryBoundary1217.packed Rebate800OrdinaryScanReads1217To1219.packed := by
  apply reuse_mixed_scan Rebate800OrdinaryScanReads1217To1219.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1219 : WideCertifiedBlock 25000 1219 1221
    Rebate800OrdinaryScanReads1217To1219.packed Rebate800OrdinaryScanReads1219To1221.packed := by
  apply reuse_mixed_scan Rebate800OrdinaryScanReads1219To1221.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1221 : WideCertifiedBlock 25000 1221 1223
    Rebate800OrdinaryScanReads1219To1221.packed Rebate800OrdinaryScanReads1221To1223.packed := by
  apply reuse_mixed_scan Rebate800OrdinaryScanReads1221To1223.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1223 : WideCertifiedBlock 25000 1223 1224
    Rebate800OrdinaryScanReads1221To1223.packed Rebate800OrdinaryScanReads1223To1224.packed := by
  apply reuse_mixed_scan Rebate800OrdinaryScanReads1223To1224.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1224 : WideCertifiedBlock 25000 1224 1226
    Rebate800OrdinaryBoundary1224.packed Rebate800OrdinaryScanReads1224To1226.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1224To1226.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1226 : WideCertifiedBlock 25000 1226 1228
    Rebate800OrdinaryScanReads1224To1226.packed Rebate800OrdinaryScanReads1226To1228.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1226To1228.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1228 : WideCertifiedBlock 25000 1228 1230
    Rebate800OrdinaryScanReads1226To1228.packed Rebate800OrdinaryScanReads1228To1230.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1228To1230.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1230 : WideCertifiedBlock 25000 1230 1232
    Rebate800OrdinaryScanReads1228To1230.packed Rebate800OrdinaryScanReads1230To1232.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1230To1232.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1232 : WideCertifiedBlock 25000 1232 1234
    Rebate800OrdinaryScanReads1230To1232.packed Rebate800OrdinaryScanReads1232To1234.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1232To1234.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1234 : WideCertifiedBlock 25000 1234 1236
    Rebate800OrdinaryScanReads1232To1234.packed Rebate800OrdinaryScanReads1234To1236.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1234To1236.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1236 : WideCertifiedBlock 25000 1236 1238
    Rebate800OrdinaryScanReads1234To1236.packed Rebate800OrdinaryScanReads1236To1238.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1236To1238.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1238 : WideCertifiedBlock 25000 1238 1240
    Rebate800OrdinaryScanReads1236To1238.packed Rebate800OrdinaryScanReads1238To1240.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1238To1240.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1240 : WideCertifiedBlock 25000 1240 1242
    Rebate800OrdinaryScanReads1238To1240.packed Rebate800OrdinaryScanReads1240To1242.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1240To1242.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1242 : WideCertifiedBlock 25000 1242 1244
    Rebate800OrdinaryScanReads1240To1242.packed Rebate800OrdinaryScanReads1242To1244.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1242To1244.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1244 : WideCertifiedBlock 25000 1244 1246
    Rebate800OrdinaryScanReads1242To1244.packed Rebate800OrdinaryScanReads1244To1246.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1244To1246.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1246 : WideCertifiedBlock 25000 1246 1248
    Rebate800OrdinaryScanReads1244To1246.packed Rebate800OrdinaryScanReads1246To1248.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1246To1248.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1248 : WideCertifiedBlock 25000 1248 1250
    Rebate800OrdinaryScanReads1246To1248.packed Rebate800OrdinaryScanReads1248To1250.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1248To1250.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1250 : WideCertifiedBlock 25000 1250 1252
    Rebate800OrdinaryScanReads1248To1250.packed Rebate800OrdinaryScanReads1250To1252.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1250To1252.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1252 : WideCertifiedBlock 25000 1252 1254
    Rebate800OrdinaryScanReads1250To1252.packed Rebate800OrdinaryScanReads1252To1254.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1252To1254.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1254 : WideCertifiedBlock 25000 1254 1256
    Rebate800OrdinaryScanReads1252To1254.packed Rebate800OrdinaryScanReads1254To1256.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1254To1256.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1256 : WideCertifiedBlock 25000 1256 1258
    Rebate800OrdinaryBoundary1256.packed Rebate800OrdinaryScanReads1256To1258.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1256To1258.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1258 : WideCertifiedBlock 25000 1258 1260
    Rebate800OrdinaryScanReads1256To1258.packed Rebate800OrdinaryScanReads1258To1260.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1258To1260.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1260 : WideCertifiedBlock 25000 1260 1262
    Rebate800OrdinaryScanReads1258To1260.packed Rebate800OrdinaryScanReads1260To1262.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1260To1262.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1262 : WideCertifiedBlock 25000 1262 1264
    Rebate800OrdinaryScanReads1260To1262.packed Rebate800OrdinaryScanReads1262To1264.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1262To1264.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1264 : WideCertifiedBlock 25000 1264 1266
    Rebate800OrdinaryScanReads1262To1264.packed Rebate800OrdinaryScanReads1264To1266.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1264To1266.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1266 : WideCertifiedBlock 25000 1266 1268
    Rebate800OrdinaryScanReads1264To1266.packed Rebate800OrdinaryScanReads1266To1268.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1266To1268.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1268 : WideCertifiedBlock 25000 1268 1270
    Rebate800OrdinaryScanReads1266To1268.packed Rebate800OrdinaryScanReads1268To1270.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1268To1270.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1270 : WideCertifiedBlock 25000 1270 1272
    Rebate800OrdinaryScanReads1268To1270.packed Rebate800OrdinaryScanReads1270To1272.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1270To1272.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1272 : WideCertifiedBlock 25000 1272 1274
    Rebate800OrdinaryScanReads1270To1272.packed Rebate800OrdinaryScanReads1272To1274.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1272To1274.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1274 : WideCertifiedBlock 25000 1274 1276
    Rebate800OrdinaryScanReads1272To1274.packed Rebate800OrdinaryScanReads1274To1276.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1274To1276.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1276 : WideCertifiedBlock 25000 1276 1278
    Rebate800OrdinaryScanReads1274To1276.packed Rebate800OrdinaryScanReads1276To1278.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1276To1278.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1278 : WideCertifiedBlock 25000 1278 1280
    Rebate800OrdinaryScanReads1276To1278.packed Rebate800OrdinaryScanReads1278To1280.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1278To1280.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1280 : WideCertifiedBlock 25000 1280 1282
    Rebate800OrdinaryScanReads1278To1280.packed Rebate800OrdinaryScanReads1280To1282.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1280To1282.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1282 : WideCertifiedBlock 25000 1282 1284
    Rebate800OrdinaryScanReads1280To1282.packed Rebate800OrdinaryScanReads1282To1284.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1282To1284.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1284 : WideCertifiedBlock 25000 1284 1286
    Rebate800OrdinaryScanReads1282To1284.packed Rebate800OrdinaryScanReads1284To1286.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1284To1286.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1286 : WideCertifiedBlock 25000 1286 1288
    Rebate800OrdinaryScanReads1284To1286.packed Rebate800OrdinaryScanReads1286To1288.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1286To1288.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

theorem replay : WideCertifiedBlock 25000 1216 1288
    Rebate800OrdinaryBoundary1216.packed Rebate800OrdinaryScanReads1286To1288.packed :=
  replay1216 |>.append replay1217 |>.append replay1219 |>.append replay1221 |>.append replay1223 |>.append replay1224 |>.append replay1226 |>.append replay1228 |>.append replay1230 |>.append replay1232 |>.append replay1234 |>.append replay1236 |>.append replay1238 |>.append replay1240 |>.append replay1242 |>.append replay1244 |>.append replay1246 |>.append replay1248 |>.append replay1250 |>.append replay1252 |>.append replay1254 |>.append replay1256 |>.append replay1258 |>.append replay1260 |>.append replay1262 |>.append replay1264 |>.append replay1266 |>.append replay1268 |>.append replay1270 |>.append replay1272 |>.append replay1274 |>.append replay1276 |>.append replay1278 |>.append replay1280 |>.append replay1282 |>.append replay1284 |>.append replay1286

end OppermannP2.HalfTerminalQuadratic.Rebate800WideRows.Batch1216To1288
