import OppermannP2.HalfTerminalQuadraticRebate800WideStages
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch1672To1704
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch1704To1736
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch1736To1768
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch1768To1800

namespace OppermannP2.HalfTerminalQuadratic.Rebate800WideRows.Batch1672To1800
open Rebate800StageReads (routing_checked)
set_option Elab.async false
set_option maxRecDepth 55000
set_option maxHeartbeats 3000000

private theorem replay1672 : WideCertifiedBlock 25000 1672 1674
    Rebate800OrdinaryBoundary1672.packed Rebate800OrdinaryScanReads1672To1674.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1672To1674.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1674 : WideCertifiedBlock 25000 1674 1676
    Rebate800OrdinaryScanReads1672To1674.packed Rebate800OrdinaryScanReads1674To1676.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1674To1676.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1676 : WideCertifiedBlock 25000 1676 1678
    Rebate800OrdinaryScanReads1674To1676.packed Rebate800OrdinaryScanReads1676To1678.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1676To1678.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1678 : WideCertifiedBlock 25000 1678 1680
    Rebate800OrdinaryScanReads1676To1678.packed Rebate800OrdinaryScanReads1678To1680.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1678To1680.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1680 : WideCertifiedBlock 25000 1680 1682
    Rebate800OrdinaryScanReads1678To1680.packed Rebate800OrdinaryScanReads1680To1682.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1680To1682.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1682 : WideCertifiedBlock 25000 1682 1684
    Rebate800OrdinaryScanReads1680To1682.packed Rebate800OrdinaryScanReads1682To1684.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1682To1684.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1684 : WideCertifiedBlock 25000 1684 1686
    Rebate800OrdinaryScanReads1682To1684.packed Rebate800OrdinaryScanReads1684To1686.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1684To1686.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1686 : WideCertifiedBlock 25000 1686 1688
    Rebate800OrdinaryScanReads1684To1686.packed Rebate800OrdinaryScanReads1686To1688.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1686To1688.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1688 : WideCertifiedBlock 25000 1688 1690
    Rebate800OrdinaryScanReads1686To1688.packed Rebate800OrdinaryScanReads1688To1690.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1688To1690.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1690 : WideCertifiedBlock 25000 1690 1692
    Rebate800OrdinaryScanReads1688To1690.packed Rebate800OrdinaryScanReads1690To1692.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1690To1692.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1692 : WideCertifiedBlock 25000 1692 1694
    Rebate800OrdinaryScanReads1690To1692.packed Rebate800OrdinaryScanReads1692To1694.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1692To1694.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1694 : WideCertifiedBlock 25000 1694 1696
    Rebate800OrdinaryScanReads1692To1694.packed Rebate800OrdinaryScanReads1694To1696.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1694To1696.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1696 : WideCertifiedBlock 25000 1696 1698
    Rebate800OrdinaryScanReads1694To1696.packed Rebate800OrdinaryScanReads1696To1698.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1696To1698.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1698 : WideCertifiedBlock 25000 1698 1700
    Rebate800OrdinaryScanReads1696To1698.packed Rebate800OrdinaryScanReads1698To1700.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1698To1700.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1700 : WideCertifiedBlock 25000 1700 1702
    Rebate800OrdinaryScanReads1698To1700.packed Rebate800OrdinaryScanReads1700To1702.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1700To1702.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1702 : WideCertifiedBlock 25000 1702 1704
    Rebate800OrdinaryScanReads1700To1702.packed Rebate800OrdinaryScanReads1702To1704.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1702To1704.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1704 : WideCertifiedBlock 25000 1704 1706
    Rebate800OrdinaryBoundary1704.packed Rebate800OrdinaryScanReads1704To1706.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1704To1706.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1706 : WideCertifiedBlock 25000 1706 1708
    Rebate800OrdinaryScanReads1704To1706.packed Rebate800OrdinaryScanReads1706To1708.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1706To1708.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1708 : WideCertifiedBlock 25000 1708 1710
    Rebate800OrdinaryScanReads1706To1708.packed Rebate800OrdinaryScanReads1708To1710.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1708To1710.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1710 : WideCertifiedBlock 25000 1710 1712
    Rebate800OrdinaryScanReads1708To1710.packed Rebate800OrdinaryScanReads1710To1712.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1710To1712.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1712 : WideCertifiedBlock 25000 1712 1714
    Rebate800OrdinaryScanReads1710To1712.packed Rebate800OrdinaryScanReads1712To1714.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1712To1714.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1714 : WideCertifiedBlock 25000 1714 1716
    Rebate800OrdinaryScanReads1712To1714.packed Rebate800OrdinaryScanReads1714To1716.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1714To1716.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1716 : WideCertifiedBlock 25000 1716 1718
    Rebate800OrdinaryScanReads1714To1716.packed Rebate800OrdinaryScanReads1716To1718.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1716To1718.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1718 : WideCertifiedBlock 25000 1718 1720
    Rebate800OrdinaryScanReads1716To1718.packed Rebate800OrdinaryScanReads1718To1720.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1718To1720.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1720 : WideCertifiedBlock 25000 1720 1722
    Rebate800OrdinaryScanReads1718To1720.packed Rebate800OrdinaryScanReads1720To1722.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1720To1722.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1722 : WideCertifiedBlock 25000 1722 1724
    Rebate800OrdinaryScanReads1720To1722.packed Rebate800OrdinaryScanReads1722To1724.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1722To1724.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1724 : WideCertifiedBlock 25000 1724 1726
    Rebate800OrdinaryScanReads1722To1724.packed Rebate800OrdinaryScanReads1724To1726.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1724To1726.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1726 : WideCertifiedBlock 25000 1726 1728
    Rebate800OrdinaryScanReads1724To1726.packed Rebate800OrdinaryScanReads1726To1728.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1726To1728.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1728 : WideCertifiedBlock 25000 1728 1730
    Rebate800OrdinaryScanReads1726To1728.packed Rebate800OrdinaryScanReads1728To1730.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1728To1730.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1730 : WideCertifiedBlock 25000 1730 1732
    Rebate800OrdinaryScanReads1728To1730.packed Rebate800OrdinaryScanReads1730To1732.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1730To1732.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1732 : WideCertifiedBlock 25000 1732 1734
    Rebate800OrdinaryScanReads1730To1732.packed Rebate800OrdinaryScanReads1732To1734.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1732To1734.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1734 : WideCertifiedBlock 25000 1734 1736
    Rebate800OrdinaryScanReads1732To1734.packed Rebate800OrdinaryScanReads1734To1736.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1734To1736.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1736 : WideCertifiedBlock 25000 1736 1738
    Rebate800OrdinaryBoundary1736.packed Rebate800OrdinaryScanReads1736To1738.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1736To1738.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1738 : WideCertifiedBlock 25000 1738 1740
    Rebate800OrdinaryScanReads1736To1738.packed Rebate800OrdinaryScanReads1738To1740.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1738To1740.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1740 : WideCertifiedBlock 25000 1740 1742
    Rebate800OrdinaryScanReads1738To1740.packed Rebate800OrdinaryScanReads1740To1742.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1740To1742.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1742 : WideCertifiedBlock 25000 1742 1744
    Rebate800OrdinaryScanReads1740To1742.packed Rebate800OrdinaryScanReads1742To1744.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1742To1744.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1744 : WideCertifiedBlock 25000 1744 1746
    Rebate800OrdinaryScanReads1742To1744.packed Rebate800OrdinaryScanReads1744To1746.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1744To1746.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1746 : WideCertifiedBlock 25000 1746 1748
    Rebate800OrdinaryScanReads1744To1746.packed Rebate800OrdinaryScanReads1746To1748.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1746To1748.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1748 : WideCertifiedBlock 25000 1748 1750
    Rebate800OrdinaryScanReads1746To1748.packed Rebate800OrdinaryScanReads1748To1750.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1748To1750.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1750 : WideCertifiedBlock 25000 1750 1752
    Rebate800OrdinaryScanReads1748To1750.packed Rebate800OrdinaryScanReads1750To1752.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1750To1752.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1752 : WideCertifiedBlock 25000 1752 1754
    Rebate800OrdinaryScanReads1750To1752.packed Rebate800OrdinaryScanReads1752To1754.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1752To1754.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1754 : WideCertifiedBlock 25000 1754 1756
    Rebate800OrdinaryScanReads1752To1754.packed Rebate800OrdinaryScanReads1754To1756.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1754To1756.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1756 : WideCertifiedBlock 25000 1756 1758
    Rebate800OrdinaryScanReads1754To1756.packed Rebate800OrdinaryScanReads1756To1758.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1756To1758.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1758 : WideCertifiedBlock 25000 1758 1760
    Rebate800OrdinaryScanReads1756To1758.packed Rebate800OrdinaryScanReads1758To1760.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1758To1760.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1760 : WideCertifiedBlock 25000 1760 1762
    Rebate800OrdinaryScanReads1758To1760.packed Rebate800OrdinaryScanReads1760To1762.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1760To1762.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1762 : WideCertifiedBlock 25000 1762 1764
    Rebate800OrdinaryScanReads1760To1762.packed Rebate800OrdinaryScanReads1762To1764.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1762To1764.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1764 : WideCertifiedBlock 25000 1764 1766
    Rebate800OrdinaryScanReads1762To1764.packed Rebate800OrdinaryScanReads1764To1766.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1764To1766.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1766 : WideCertifiedBlock 25000 1766 1768
    Rebate800OrdinaryScanReads1764To1766.packed Rebate800OrdinaryScanReads1766To1768.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1766To1768.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1768 : WideCertifiedBlock 25000 1768 1770
    Rebate800OrdinaryBoundary1768.packed Rebate800OrdinaryScanReads1768To1770.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1768To1770.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1770 : WideCertifiedBlock 25000 1770 1772
    Rebate800OrdinaryScanReads1768To1770.packed Rebate800OrdinaryScanReads1770To1772.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1770To1772.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1772 : WideCertifiedBlock 25000 1772 1774
    Rebate800OrdinaryScanReads1770To1772.packed Rebate800OrdinaryScanReads1772To1774.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1772To1774.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1774 : WideCertifiedBlock 25000 1774 1776
    Rebate800OrdinaryScanReads1772To1774.packed Rebate800OrdinaryScanReads1774To1776.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1774To1776.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1776 : WideCertifiedBlock 25000 1776 1778
    Rebate800OrdinaryScanReads1774To1776.packed Rebate800OrdinaryScanReads1776To1778.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1776To1778.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1778 : WideCertifiedBlock 25000 1778 1780
    Rebate800OrdinaryScanReads1776To1778.packed Rebate800OrdinaryScanReads1778To1780.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1778To1780.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1780 : WideCertifiedBlock 25000 1780 1782
    Rebate800OrdinaryScanReads1778To1780.packed Rebate800OrdinaryScanReads1780To1782.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1780To1782.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1782 : WideCertifiedBlock 25000 1782 1784
    Rebate800OrdinaryScanReads1780To1782.packed Rebate800OrdinaryScanReads1782To1784.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1782To1784.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1784 : WideCertifiedBlock 25000 1784 1786
    Rebate800OrdinaryScanReads1782To1784.packed Rebate800OrdinaryScanReads1784To1786.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1784To1786.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1786 : WideCertifiedBlock 25000 1786 1788
    Rebate800OrdinaryScanReads1784To1786.packed Rebate800OrdinaryScanReads1786To1788.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1786To1788.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1788 : WideCertifiedBlock 25000 1788 1790
    Rebate800OrdinaryScanReads1786To1788.packed Rebate800OrdinaryScanReads1788To1790.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1788To1790.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1790 : WideCertifiedBlock 25000 1790 1792
    Rebate800OrdinaryScanReads1788To1790.packed Rebate800OrdinaryScanReads1790To1792.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1790To1792.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1792 : WideCertifiedBlock 25000 1792 1794
    Rebate800OrdinaryScanReads1790To1792.packed Rebate800OrdinaryScanReads1792To1794.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1792To1794.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1794 : WideCertifiedBlock 25000 1794 1796
    Rebate800OrdinaryScanReads1792To1794.packed Rebate800OrdinaryScanReads1794To1796.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1794To1796.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1796 : WideCertifiedBlock 25000 1796 1798
    Rebate800OrdinaryScanReads1794To1796.packed Rebate800OrdinaryScanReads1796To1798.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1796To1798.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1798 : WideCertifiedBlock 25000 1798 1800
    Rebate800OrdinaryScanReads1796To1798.packed Rebate800OrdinaryScanReads1798To1800.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1798To1800.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

theorem replay : WideCertifiedBlock 25000 1672 1800
    Rebate800OrdinaryBoundary1672.packed Rebate800OrdinaryScanReads1798To1800.packed :=
  replay1672 |>.append replay1674 |>.append replay1676 |>.append replay1678 |>.append replay1680 |>.append replay1682 |>.append replay1684 |>.append replay1686 |>.append replay1688 |>.append replay1690 |>.append replay1692 |>.append replay1694 |>.append replay1696 |>.append replay1698 |>.append replay1700 |>.append replay1702 |>.append replay1704 |>.append replay1706 |>.append replay1708 |>.append replay1710 |>.append replay1712 |>.append replay1714 |>.append replay1716 |>.append replay1718 |>.append replay1720 |>.append replay1722 |>.append replay1724 |>.append replay1726 |>.append replay1728 |>.append replay1730 |>.append replay1732 |>.append replay1734 |>.append replay1736 |>.append replay1738 |>.append replay1740 |>.append replay1742 |>.append replay1744 |>.append replay1746 |>.append replay1748 |>.append replay1750 |>.append replay1752 |>.append replay1754 |>.append replay1756 |>.append replay1758 |>.append replay1760 |>.append replay1762 |>.append replay1764 |>.append replay1766 |>.append replay1768 |>.append replay1770 |>.append replay1772 |>.append replay1774 |>.append replay1776 |>.append replay1778 |>.append replay1780 |>.append replay1782 |>.append replay1784 |>.append replay1786 |>.append replay1788 |>.append replay1790 |>.append replay1792 |>.append replay1794 |>.append replay1796 |>.append replay1798

end OppermannP2.HalfTerminalQuadratic.Rebate800WideRows.Batch1672To1800
