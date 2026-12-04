import OppermannP2.HalfTerminalQuadraticRebate800WideStages
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch1416To1448
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch1448To1480
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch1480To1512
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch1512To1544

namespace OppermannP2.HalfTerminalQuadratic.Rebate800WideRows.Batch1416To1544
open Rebate800StageReads (routing_checked)
set_option Elab.async false
set_option maxRecDepth 55000
set_option maxHeartbeats 3000000

private theorem replay1416 : WideCertifiedBlock 25000 1416 1418
    Rebate800OrdinaryBoundary1416.packed Rebate800OrdinaryScanReads1416To1418.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1416To1418.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1418 : WideCertifiedBlock 25000 1418 1420
    Rebate800OrdinaryScanReads1416To1418.packed Rebate800OrdinaryScanReads1418To1420.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1418To1420.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1420 : WideCertifiedBlock 25000 1420 1422
    Rebate800OrdinaryScanReads1418To1420.packed Rebate800OrdinaryScanReads1420To1422.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1420To1422.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1422 : WideCertifiedBlock 25000 1422 1424
    Rebate800OrdinaryScanReads1420To1422.packed Rebate800OrdinaryScanReads1422To1424.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1422To1424.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1424 : WideCertifiedBlock 25000 1424 1426
    Rebate800OrdinaryScanReads1422To1424.packed Rebate800OrdinaryScanReads1424To1426.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1424To1426.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1426 : WideCertifiedBlock 25000 1426 1428
    Rebate800OrdinaryScanReads1424To1426.packed Rebate800OrdinaryScanReads1426To1428.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1426To1428.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1428 : WideCertifiedBlock 25000 1428 1430
    Rebate800OrdinaryScanReads1426To1428.packed Rebate800OrdinaryScanReads1428To1430.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1428To1430.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1430 : WideCertifiedBlock 25000 1430 1432
    Rebate800OrdinaryScanReads1428To1430.packed Rebate800OrdinaryScanReads1430To1432.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1430To1432.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1432 : WideCertifiedBlock 25000 1432 1434
    Rebate800OrdinaryScanReads1430To1432.packed Rebate800OrdinaryScanReads1432To1434.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1432To1434.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1434 : WideCertifiedBlock 25000 1434 1436
    Rebate800OrdinaryScanReads1432To1434.packed Rebate800OrdinaryScanReads1434To1436.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1434To1436.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1436 : WideCertifiedBlock 25000 1436 1438
    Rebate800OrdinaryScanReads1434To1436.packed Rebate800OrdinaryScanReads1436To1438.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1436To1438.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1438 : WideCertifiedBlock 25000 1438 1440
    Rebate800OrdinaryScanReads1436To1438.packed Rebate800OrdinaryScanReads1438To1440.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1438To1440.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1440 : WideCertifiedBlock 25000 1440 1442
    Rebate800OrdinaryScanReads1438To1440.packed Rebate800OrdinaryScanReads1440To1442.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1440To1442.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1442 : WideCertifiedBlock 25000 1442 1444
    Rebate800OrdinaryScanReads1440To1442.packed Rebate800OrdinaryScanReads1442To1444.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1442To1444.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1444 : WideCertifiedBlock 25000 1444 1446
    Rebate800OrdinaryScanReads1442To1444.packed Rebate800OrdinaryScanReads1444To1446.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1444To1446.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1446 : WideCertifiedBlock 25000 1446 1448
    Rebate800OrdinaryScanReads1444To1446.packed Rebate800OrdinaryScanReads1446To1448.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads1446To1448.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1448 : WideCertifiedBlock 25000 1448 1450
    Rebate800OrdinaryBoundary1448.packed Rebate800OrdinaryScanReads1448To1450.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1448To1450.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1450 : WideCertifiedBlock 25000 1450 1452
    Rebate800OrdinaryScanReads1448To1450.packed Rebate800OrdinaryScanReads1450To1452.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1450To1452.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1452 : WideCertifiedBlock 25000 1452 1454
    Rebate800OrdinaryScanReads1450To1452.packed Rebate800OrdinaryScanReads1452To1454.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1452To1454.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1454 : WideCertifiedBlock 25000 1454 1456
    Rebate800OrdinaryScanReads1452To1454.packed Rebate800OrdinaryScanReads1454To1456.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1454To1456.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1456 : WideCertifiedBlock 25000 1456 1458
    Rebate800OrdinaryScanReads1454To1456.packed Rebate800OrdinaryScanReads1456To1458.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1456To1458.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1458 : WideCertifiedBlock 25000 1458 1460
    Rebate800OrdinaryScanReads1456To1458.packed Rebate800OrdinaryScanReads1458To1460.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1458To1460.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1460 : WideCertifiedBlock 25000 1460 1462
    Rebate800OrdinaryScanReads1458To1460.packed Rebate800OrdinaryScanReads1460To1462.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1460To1462.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1462 : WideCertifiedBlock 25000 1462 1464
    Rebate800OrdinaryScanReads1460To1462.packed Rebate800OrdinaryScanReads1462To1464.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1462To1464.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1464 : WideCertifiedBlock 25000 1464 1466
    Rebate800OrdinaryScanReads1462To1464.packed Rebate800OrdinaryScanReads1464To1466.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1464To1466.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1466 : WideCertifiedBlock 25000 1466 1468
    Rebate800OrdinaryScanReads1464To1466.packed Rebate800OrdinaryScanReads1466To1468.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1466To1468.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1468 : WideCertifiedBlock 25000 1468 1470
    Rebate800OrdinaryScanReads1466To1468.packed Rebate800OrdinaryScanReads1468To1470.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1468To1470.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1470 : WideCertifiedBlock 25000 1470 1472
    Rebate800OrdinaryScanReads1468To1470.packed Rebate800OrdinaryScanReads1470To1472.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1470To1472.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1472 : WideCertifiedBlock 25000 1472 1474
    Rebate800OrdinaryScanReads1470To1472.packed Rebate800OrdinaryScanReads1472To1474.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1472To1474.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1474 : WideCertifiedBlock 25000 1474 1476
    Rebate800OrdinaryScanReads1472To1474.packed Rebate800OrdinaryScanReads1474To1476.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1474To1476.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1476 : WideCertifiedBlock 25000 1476 1478
    Rebate800OrdinaryScanReads1474To1476.packed Rebate800OrdinaryScanReads1476To1478.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1476To1478.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1478 : WideCertifiedBlock 25000 1478 1480
    Rebate800OrdinaryScanReads1476To1478.packed Rebate800OrdinaryScanReads1478To1480.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1478To1480.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1480 : WideCertifiedBlock 25000 1480 1482
    Rebate800OrdinaryBoundary1480.packed Rebate800OrdinaryScanReads1480To1482.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1480To1482.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1482 : WideCertifiedBlock 25000 1482 1484
    Rebate800OrdinaryScanReads1480To1482.packed Rebate800OrdinaryScanReads1482To1484.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1482To1484.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1484 : WideCertifiedBlock 25000 1484 1486
    Rebate800OrdinaryScanReads1482To1484.packed Rebate800OrdinaryScanReads1484To1486.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1484To1486.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1486 : WideCertifiedBlock 25000 1486 1488
    Rebate800OrdinaryScanReads1484To1486.packed Rebate800OrdinaryScanReads1486To1488.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1486To1488.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1488 : WideCertifiedBlock 25000 1488 1490
    Rebate800OrdinaryScanReads1486To1488.packed Rebate800OrdinaryScanReads1488To1490.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1488To1490.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1490 : WideCertifiedBlock 25000 1490 1492
    Rebate800OrdinaryScanReads1488To1490.packed Rebate800OrdinaryScanReads1490To1492.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1490To1492.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1492 : WideCertifiedBlock 25000 1492 1494
    Rebate800OrdinaryScanReads1490To1492.packed Rebate800OrdinaryScanReads1492To1494.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1492To1494.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1494 : WideCertifiedBlock 25000 1494 1496
    Rebate800OrdinaryScanReads1492To1494.packed Rebate800OrdinaryScanReads1494To1496.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1494To1496.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1496 : WideCertifiedBlock 25000 1496 1498
    Rebate800OrdinaryScanReads1494To1496.packed Rebate800OrdinaryScanReads1496To1498.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1496To1498.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1498 : WideCertifiedBlock 25000 1498 1500
    Rebate800OrdinaryScanReads1496To1498.packed Rebate800OrdinaryScanReads1498To1500.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1498To1500.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1500 : WideCertifiedBlock 25000 1500 1502
    Rebate800OrdinaryScanReads1498To1500.packed Rebate800OrdinaryScanReads1500To1502.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1500To1502.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1502 : WideCertifiedBlock 25000 1502 1504
    Rebate800OrdinaryScanReads1500To1502.packed Rebate800OrdinaryScanReads1502To1504.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1502To1504.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1504 : WideCertifiedBlock 25000 1504 1506
    Rebate800OrdinaryScanReads1502To1504.packed Rebate800OrdinaryScanReads1504To1506.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1504To1506.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1506 : WideCertifiedBlock 25000 1506 1508
    Rebate800OrdinaryScanReads1504To1506.packed Rebate800OrdinaryScanReads1506To1508.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1506To1508.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1508 : WideCertifiedBlock 25000 1508 1510
    Rebate800OrdinaryScanReads1506To1508.packed Rebate800OrdinaryScanReads1508To1510.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1508To1510.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1510 : WideCertifiedBlock 25000 1510 1512
    Rebate800OrdinaryScanReads1508To1510.packed Rebate800OrdinaryScanReads1510To1512.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1510To1512.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1512 : WideCertifiedBlock 25000 1512 1514
    Rebate800OrdinaryBoundary1512.packed Rebate800OrdinaryScanReads1512To1514.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1512To1514.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1514 : WideCertifiedBlock 25000 1514 1516
    Rebate800OrdinaryScanReads1512To1514.packed Rebate800OrdinaryScanReads1514To1516.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1514To1516.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1516 : WideCertifiedBlock 25000 1516 1518
    Rebate800OrdinaryScanReads1514To1516.packed Rebate800OrdinaryScanReads1516To1518.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1516To1518.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1518 : WideCertifiedBlock 25000 1518 1520
    Rebate800OrdinaryScanReads1516To1518.packed Rebate800OrdinaryScanReads1518To1520.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1518To1520.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1520 : WideCertifiedBlock 25000 1520 1522
    Rebate800OrdinaryScanReads1518To1520.packed Rebate800OrdinaryScanReads1520To1522.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1520To1522.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1522 : WideCertifiedBlock 25000 1522 1524
    Rebate800OrdinaryScanReads1520To1522.packed Rebate800OrdinaryScanReads1522To1524.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1522To1524.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1524 : WideCertifiedBlock 25000 1524 1526
    Rebate800OrdinaryScanReads1522To1524.packed Rebate800OrdinaryScanReads1524To1526.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1524To1526.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1526 : WideCertifiedBlock 25000 1526 1528
    Rebate800OrdinaryScanReads1524To1526.packed Rebate800OrdinaryScanReads1526To1528.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1526To1528.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1528 : WideCertifiedBlock 25000 1528 1530
    Rebate800OrdinaryScanReads1526To1528.packed Rebate800OrdinaryScanReads1528To1530.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1528To1530.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1530 : WideCertifiedBlock 25000 1530 1532
    Rebate800OrdinaryScanReads1528To1530.packed Rebate800OrdinaryScanReads1530To1532.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1530To1532.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1532 : WideCertifiedBlock 25000 1532 1534
    Rebate800OrdinaryScanReads1530To1532.packed Rebate800OrdinaryScanReads1532To1534.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1532To1534.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1534 : WideCertifiedBlock 25000 1534 1536
    Rebate800OrdinaryScanReads1532To1534.packed Rebate800OrdinaryScanReads1534To1536.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1534To1536.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1536 : WideCertifiedBlock 25000 1536 1538
    Rebate800OrdinaryScanReads1534To1536.packed Rebate800OrdinaryScanReads1536To1538.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1536To1538.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1538 : WideCertifiedBlock 25000 1538 1540
    Rebate800OrdinaryScanReads1536To1538.packed Rebate800OrdinaryScanReads1538To1540.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1538To1540.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1540 : WideCertifiedBlock 25000 1540 1542
    Rebate800OrdinaryScanReads1538To1540.packed Rebate800OrdinaryScanReads1540To1542.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1540To1542.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1542 : WideCertifiedBlock 25000 1542 1544
    Rebate800OrdinaryScanReads1540To1542.packed Rebate800OrdinaryScanReads1542To1544.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1542To1544.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

theorem replay : WideCertifiedBlock 25000 1416 1544
    Rebate800OrdinaryBoundary1416.packed Rebate800OrdinaryScanReads1542To1544.packed :=
  replay1416 |>.append replay1418 |>.append replay1420 |>.append replay1422 |>.append replay1424 |>.append replay1426 |>.append replay1428 |>.append replay1430 |>.append replay1432 |>.append replay1434 |>.append replay1436 |>.append replay1438 |>.append replay1440 |>.append replay1442 |>.append replay1444 |>.append replay1446 |>.append replay1448 |>.append replay1450 |>.append replay1452 |>.append replay1454 |>.append replay1456 |>.append replay1458 |>.append replay1460 |>.append replay1462 |>.append replay1464 |>.append replay1466 |>.append replay1468 |>.append replay1470 |>.append replay1472 |>.append replay1474 |>.append replay1476 |>.append replay1478 |>.append replay1480 |>.append replay1482 |>.append replay1484 |>.append replay1486 |>.append replay1488 |>.append replay1490 |>.append replay1492 |>.append replay1494 |>.append replay1496 |>.append replay1498 |>.append replay1500 |>.append replay1502 |>.append replay1504 |>.append replay1506 |>.append replay1508 |>.append replay1510 |>.append replay1512 |>.append replay1514 |>.append replay1516 |>.append replay1518 |>.append replay1520 |>.append replay1522 |>.append replay1524 |>.append replay1526 |>.append replay1528 |>.append replay1530 |>.append replay1532 |>.append replay1534 |>.append replay1536 |>.append replay1538 |>.append replay1540 |>.append replay1542

end OppermannP2.HalfTerminalQuadratic.Rebate800WideRows.Batch1416To1544
