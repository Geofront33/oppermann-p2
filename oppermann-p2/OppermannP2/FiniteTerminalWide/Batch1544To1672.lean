import OppermannP2.HalfTerminalQuadraticRebate800WideStages
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch1544To1576
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch1576To1608
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch1608To1640
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch1640To1672

namespace OppermannP2.HalfTerminalQuadratic.Rebate800WideRows.Batch1544To1672
open Rebate800StageReads (routing_checked)
set_option Elab.async false
set_option maxRecDepth 55000
set_option maxHeartbeats 3000000

private theorem replay1544 : WideCertifiedBlock 25000 1544 1546
    Rebate800OrdinaryBoundary1544.packed Rebate800OrdinaryScanReads1544To1546.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1544To1546.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1546 : WideCertifiedBlock 25000 1546 1548
    Rebate800OrdinaryScanReads1544To1546.packed Rebate800OrdinaryScanReads1546To1548.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1546To1548.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1548 : WideCertifiedBlock 25000 1548 1550
    Rebate800OrdinaryScanReads1546To1548.packed Rebate800OrdinaryScanReads1548To1550.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1548To1550.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1550 : WideCertifiedBlock 25000 1550 1552
    Rebate800OrdinaryScanReads1548To1550.packed Rebate800OrdinaryScanReads1550To1552.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1550To1552.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1552 : WideCertifiedBlock 25000 1552 1554
    Rebate800OrdinaryScanReads1550To1552.packed Rebate800OrdinaryScanReads1552To1554.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1552To1554.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1554 : WideCertifiedBlock 25000 1554 1556
    Rebate800OrdinaryScanReads1552To1554.packed Rebate800OrdinaryScanReads1554To1556.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1554To1556.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1556 : WideCertifiedBlock 25000 1556 1558
    Rebate800OrdinaryScanReads1554To1556.packed Rebate800OrdinaryScanReads1556To1558.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1556To1558.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1558 : WideCertifiedBlock 25000 1558 1560
    Rebate800OrdinaryScanReads1556To1558.packed Rebate800OrdinaryScanReads1558To1560.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1558To1560.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1560 : WideCertifiedBlock 25000 1560 1562
    Rebate800OrdinaryScanReads1558To1560.packed Rebate800OrdinaryScanReads1560To1562.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1560To1562.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1562 : WideCertifiedBlock 25000 1562 1564
    Rebate800OrdinaryScanReads1560To1562.packed Rebate800OrdinaryScanReads1562To1564.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1562To1564.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1564 : WideCertifiedBlock 25000 1564 1566
    Rebate800OrdinaryScanReads1562To1564.packed Rebate800OrdinaryScanReads1564To1566.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1564To1566.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1566 : WideCertifiedBlock 25000 1566 1568
    Rebate800OrdinaryScanReads1564To1566.packed Rebate800OrdinaryScanReads1566To1568.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1566To1568.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1568 : WideCertifiedBlock 25000 1568 1570
    Rebate800OrdinaryScanReads1566To1568.packed Rebate800OrdinaryScanReads1568To1570.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1568To1570.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1570 : WideCertifiedBlock 25000 1570 1572
    Rebate800OrdinaryScanReads1568To1570.packed Rebate800OrdinaryScanReads1570To1572.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1570To1572.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1572 : WideCertifiedBlock 25000 1572 1574
    Rebate800OrdinaryScanReads1570To1572.packed Rebate800OrdinaryScanReads1572To1574.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1572To1574.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1574 : WideCertifiedBlock 25000 1574 1576
    Rebate800OrdinaryScanReads1572To1574.packed Rebate800OrdinaryScanReads1574To1576.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1574To1576.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1576 : WideCertifiedBlock 25000 1576 1578
    Rebate800OrdinaryBoundary1576.packed Rebate800OrdinaryScanReads1576To1578.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1576To1578.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1578 : WideCertifiedBlock 25000 1578 1580
    Rebate800OrdinaryScanReads1576To1578.packed Rebate800OrdinaryScanReads1578To1580.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1578To1580.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1580 : WideCertifiedBlock 25000 1580 1582
    Rebate800OrdinaryScanReads1578To1580.packed Rebate800OrdinaryScanReads1580To1582.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1580To1582.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1582 : WideCertifiedBlock 25000 1582 1584
    Rebate800OrdinaryScanReads1580To1582.packed Rebate800OrdinaryScanReads1582To1584.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1582To1584.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1584 : WideCertifiedBlock 25000 1584 1586
    Rebate800OrdinaryScanReads1582To1584.packed Rebate800OrdinaryScanReads1584To1586.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1584To1586.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1586 : WideCertifiedBlock 25000 1586 1588
    Rebate800OrdinaryScanReads1584To1586.packed Rebate800OrdinaryScanReads1586To1588.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1586To1588.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1588 : WideCertifiedBlock 25000 1588 1590
    Rebate800OrdinaryScanReads1586To1588.packed Rebate800OrdinaryScanReads1588To1590.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1588To1590.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1590 : WideCertifiedBlock 25000 1590 1592
    Rebate800OrdinaryScanReads1588To1590.packed Rebate800OrdinaryScanReads1590To1592.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1590To1592.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1592 : WideCertifiedBlock 25000 1592 1594
    Rebate800OrdinaryScanReads1590To1592.packed Rebate800OrdinaryScanReads1592To1594.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1592To1594.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1594 : WideCertifiedBlock 25000 1594 1596
    Rebate800OrdinaryScanReads1592To1594.packed Rebate800OrdinaryScanReads1594To1596.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1594To1596.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1596 : WideCertifiedBlock 25000 1596 1598
    Rebate800OrdinaryScanReads1594To1596.packed Rebate800OrdinaryScanReads1596To1598.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1596To1598.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1598 : WideCertifiedBlock 25000 1598 1600
    Rebate800OrdinaryScanReads1596To1598.packed Rebate800OrdinaryScanReads1598To1600.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1598To1600.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1600 : WideCertifiedBlock 25000 1600 1602
    Rebate800OrdinaryScanReads1598To1600.packed Rebate800OrdinaryScanReads1600To1602.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1600To1602.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1602 : WideCertifiedBlock 25000 1602 1604
    Rebate800OrdinaryScanReads1600To1602.packed Rebate800OrdinaryScanReads1602To1604.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1602To1604.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1604 : WideCertifiedBlock 25000 1604 1606
    Rebate800OrdinaryScanReads1602To1604.packed Rebate800OrdinaryScanReads1604To1606.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1604To1606.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1606 : WideCertifiedBlock 25000 1606 1608
    Rebate800OrdinaryScanReads1604To1606.packed Rebate800OrdinaryScanReads1606To1608.packed := by
  apply reuse_quadratic_scan Rebate800OrdinaryScanReads1606To1608.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1608 : WideCertifiedBlock 25000 1608 1610
    Rebate800OrdinaryBoundary1608.packed Rebate800OrdinaryScanReads1608To1610.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1608To1610.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1610 : WideCertifiedBlock 25000 1610 1612
    Rebate800OrdinaryScanReads1608To1610.packed Rebate800OrdinaryScanReads1610To1612.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1610To1612.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1612 : WideCertifiedBlock 25000 1612 1614
    Rebate800OrdinaryScanReads1610To1612.packed Rebate800OrdinaryScanReads1612To1614.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1612To1614.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1614 : WideCertifiedBlock 25000 1614 1616
    Rebate800OrdinaryScanReads1612To1614.packed Rebate800OrdinaryScanReads1614To1616.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1614To1616.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1616 : WideCertifiedBlock 25000 1616 1618
    Rebate800OrdinaryScanReads1614To1616.packed Rebate800OrdinaryScanReads1616To1618.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1616To1618.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1618 : WideCertifiedBlock 25000 1618 1620
    Rebate800OrdinaryScanReads1616To1618.packed Rebate800OrdinaryScanReads1618To1620.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1618To1620.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1620 : WideCertifiedBlock 25000 1620 1622
    Rebate800OrdinaryScanReads1618To1620.packed Rebate800OrdinaryScanReads1620To1622.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1620To1622.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1622 : WideCertifiedBlock 25000 1622 1624
    Rebate800OrdinaryScanReads1620To1622.packed Rebate800OrdinaryScanReads1622To1624.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1622To1624.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1624 : WideCertifiedBlock 25000 1624 1626
    Rebate800OrdinaryScanReads1622To1624.packed Rebate800OrdinaryScanReads1624To1626.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1624To1626.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1626 : WideCertifiedBlock 25000 1626 1628
    Rebate800OrdinaryScanReads1624To1626.packed Rebate800OrdinaryScanReads1626To1628.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1626To1628.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1628 : WideCertifiedBlock 25000 1628 1630
    Rebate800OrdinaryScanReads1626To1628.packed Rebate800OrdinaryScanReads1628To1630.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1628To1630.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1630 : WideCertifiedBlock 25000 1630 1632
    Rebate800OrdinaryScanReads1628To1630.packed Rebate800OrdinaryScanReads1630To1632.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1630To1632.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1632 : WideCertifiedBlock 25000 1632 1634
    Rebate800OrdinaryScanReads1630To1632.packed Rebate800OrdinaryScanReads1632To1634.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1632To1634.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1634 : WideCertifiedBlock 25000 1634 1636
    Rebate800OrdinaryScanReads1632To1634.packed Rebate800OrdinaryScanReads1634To1636.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1634To1636.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1636 : WideCertifiedBlock 25000 1636 1638
    Rebate800OrdinaryScanReads1634To1636.packed Rebate800OrdinaryScanReads1636To1638.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1636To1638.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1638 : WideCertifiedBlock 25000 1638 1640
    Rebate800OrdinaryScanReads1636To1638.packed Rebate800OrdinaryScanReads1638To1640.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1638To1640.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1640 : WideCertifiedBlock 25000 1640 1642
    Rebate800OrdinaryBoundary1640.packed Rebate800OrdinaryScanReads1640To1642.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1640To1642.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1642 : WideCertifiedBlock 25000 1642 1644
    Rebate800OrdinaryScanReads1640To1642.packed Rebate800OrdinaryScanReads1642To1644.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1642To1644.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1644 : WideCertifiedBlock 25000 1644 1646
    Rebate800OrdinaryScanReads1642To1644.packed Rebate800OrdinaryScanReads1644To1646.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1644To1646.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1646 : WideCertifiedBlock 25000 1646 1648
    Rebate800OrdinaryScanReads1644To1646.packed Rebate800OrdinaryScanReads1646To1648.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1646To1648.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1648 : WideCertifiedBlock 25000 1648 1650
    Rebate800OrdinaryScanReads1646To1648.packed Rebate800OrdinaryScanReads1648To1650.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1648To1650.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1650 : WideCertifiedBlock 25000 1650 1652
    Rebate800OrdinaryScanReads1648To1650.packed Rebate800OrdinaryScanReads1650To1652.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1650To1652.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1652 : WideCertifiedBlock 25000 1652 1654
    Rebate800OrdinaryScanReads1650To1652.packed Rebate800OrdinaryScanReads1652To1654.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1652To1654.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1654 : WideCertifiedBlock 25000 1654 1656
    Rebate800OrdinaryScanReads1652To1654.packed Rebate800OrdinaryScanReads1654To1656.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1654To1656.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1656 : WideCertifiedBlock 25000 1656 1658
    Rebate800OrdinaryScanReads1654To1656.packed Rebate800OrdinaryScanReads1656To1658.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1656To1658.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1658 : WideCertifiedBlock 25000 1658 1660
    Rebate800OrdinaryScanReads1656To1658.packed Rebate800OrdinaryScanReads1658To1660.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1658To1660.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1660 : WideCertifiedBlock 25000 1660 1662
    Rebate800OrdinaryScanReads1658To1660.packed Rebate800OrdinaryScanReads1660To1662.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1660To1662.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1662 : WideCertifiedBlock 25000 1662 1664
    Rebate800OrdinaryScanReads1660To1662.packed Rebate800OrdinaryScanReads1662To1664.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1662To1664.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1664 : WideCertifiedBlock 25000 1664 1666
    Rebate800OrdinaryScanReads1662To1664.packed Rebate800OrdinaryScanReads1664To1666.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1664To1666.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1666 : WideCertifiedBlock 25000 1666 1668
    Rebate800OrdinaryScanReads1664To1666.packed Rebate800OrdinaryScanReads1666To1668.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1666To1668.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1668 : WideCertifiedBlock 25000 1668 1670
    Rebate800OrdinaryScanReads1666To1668.packed Rebate800OrdinaryScanReads1668To1670.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1668To1670.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1670 : WideCertifiedBlock 25000 1670 1672
    Rebate800OrdinaryScanReads1668To1670.packed Rebate800OrdinaryScanReads1670To1672.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1670To1672.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

theorem replay : WideCertifiedBlock 25000 1544 1672
    Rebate800OrdinaryBoundary1544.packed Rebate800OrdinaryScanReads1670To1672.packed :=
  replay1544 |>.append replay1546 |>.append replay1548 |>.append replay1550 |>.append replay1552 |>.append replay1554 |>.append replay1556 |>.append replay1558 |>.append replay1560 |>.append replay1562 |>.append replay1564 |>.append replay1566 |>.append replay1568 |>.append replay1570 |>.append replay1572 |>.append replay1574 |>.append replay1576 |>.append replay1578 |>.append replay1580 |>.append replay1582 |>.append replay1584 |>.append replay1586 |>.append replay1588 |>.append replay1590 |>.append replay1592 |>.append replay1594 |>.append replay1596 |>.append replay1598 |>.append replay1600 |>.append replay1602 |>.append replay1604 |>.append replay1606 |>.append replay1608 |>.append replay1610 |>.append replay1612 |>.append replay1614 |>.append replay1616 |>.append replay1618 |>.append replay1620 |>.append replay1622 |>.append replay1624 |>.append replay1626 |>.append replay1628 |>.append replay1630 |>.append replay1632 |>.append replay1634 |>.append replay1636 |>.append replay1638 |>.append replay1640 |>.append replay1642 |>.append replay1644 |>.append replay1646 |>.append replay1648 |>.append replay1650 |>.append replay1652 |>.append replay1654 |>.append replay1656 |>.append replay1658 |>.append replay1660 |>.append replay1662 |>.append replay1664 |>.append replay1666 |>.append replay1668 |>.append replay1670

end OppermannP2.HalfTerminalQuadratic.Rebate800WideRows.Batch1544To1672
