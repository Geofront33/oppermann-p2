import OppermannP2.HalfTerminalQuadraticRebate800WideStages
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch710To742
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch742To774
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch774To806
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch806To838

namespace OppermannP2.HalfTerminalQuadratic.Rebate800WideRows.Batch710To838
open Rebate800StageReads (routing_checked)
set_option Elab.async false
set_option maxRecDepth 55000
set_option maxHeartbeats 3000000

private theorem replay710 : WideCertifiedBlock 25000 710 712
    Rebate800OrdinaryBoundary710.packed Rebate800OrdinaryScanReads710To712.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads710To712.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay712 : WideCertifiedBlock 25000 712 714
    Rebate800OrdinaryScanReads710To712.packed Rebate800OrdinaryScanReads712To714.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads712To714.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay714 : WideCertifiedBlock 25000 714 716
    Rebate800OrdinaryScanReads712To714.packed Rebate800OrdinaryScanReads714To716.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads714To716.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay716 : WideCertifiedBlock 25000 716 718
    Rebate800OrdinaryScanReads714To716.packed Rebate800OrdinaryScanReads716To718.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads716To718.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay718 : WideCertifiedBlock 25000 718 720
    Rebate800OrdinaryScanReads716To718.packed Rebate800OrdinaryScanReads718To720.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads718To720.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay720 : WideCertifiedBlock 25000 720 722
    Rebate800OrdinaryScanReads718To720.packed Rebate800OrdinaryScanReads720To722.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads720To722.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay722 : WideCertifiedBlock 25000 722 724
    Rebate800OrdinaryScanReads720To722.packed Rebate800OrdinaryScanReads722To724.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads722To724.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay724 : WideCertifiedBlock 25000 724 726
    Rebate800OrdinaryScanReads722To724.packed Rebate800OrdinaryScanReads724To726.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads724To726.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay726 : WideCertifiedBlock 25000 726 728
    Rebate800OrdinaryScanReads724To726.packed Rebate800OrdinaryScanReads726To728.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads726To728.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay728 : WideCertifiedBlock 25000 728 730
    Rebate800OrdinaryScanReads726To728.packed Rebate800OrdinaryScanReads728To730.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads728To730.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay730 : WideCertifiedBlock 25000 730 732
    Rebate800OrdinaryScanReads728To730.packed Rebate800OrdinaryScanReads730To732.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads730To732.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay732 : WideCertifiedBlock 25000 732 734
    Rebate800OrdinaryScanReads730To732.packed Rebate800OrdinaryScanReads732To734.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads732To734.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay734 : WideCertifiedBlock 25000 734 736
    Rebate800OrdinaryScanReads732To734.packed Rebate800OrdinaryScanReads734To736.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads734To736.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay736 : WideCertifiedBlock 25000 736 738
    Rebate800OrdinaryScanReads734To736.packed Rebate800OrdinaryScanReads736To738.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads736To738.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay738 : WideCertifiedBlock 25000 738 740
    Rebate800OrdinaryScanReads736To738.packed Rebate800OrdinaryScanReads738To740.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads738To740.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay740 : WideCertifiedBlock 25000 740 742
    Rebate800OrdinaryScanReads738To740.packed Rebate800OrdinaryScanReads740To742.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads740To742.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay742 : WideCertifiedBlock 25000 742 744
    Rebate800OrdinaryBoundary742.packed Rebate800OrdinaryScanReads742To744.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads742To744.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay744 : WideCertifiedBlock 25000 744 746
    Rebate800OrdinaryScanReads742To744.packed Rebate800OrdinaryScanReads744To746.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads744To746.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay746 : WideCertifiedBlock 25000 746 748
    Rebate800OrdinaryScanReads744To746.packed Rebate800OrdinaryScanReads746To748.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads746To748.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay748 : WideCertifiedBlock 25000 748 750
    Rebate800OrdinaryScanReads746To748.packed Rebate800OrdinaryScanReads748To750.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads748To750.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay750 : WideCertifiedBlock 25000 750 752
    Rebate800OrdinaryScanReads748To750.packed Rebate800OrdinaryScanReads750To752.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads750To752.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay752 : WideCertifiedBlock 25000 752 754
    Rebate800OrdinaryScanReads750To752.packed Rebate800OrdinaryScanReads752To754.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads752To754.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay754 : WideCertifiedBlock 25000 754 756
    Rebate800OrdinaryScanReads752To754.packed Rebate800OrdinaryScanReads754To756.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads754To756.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay756 : WideCertifiedBlock 25000 756 758
    Rebate800OrdinaryScanReads754To756.packed Rebate800OrdinaryScanReads756To758.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads756To758.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay758 : WideCertifiedBlock 25000 758 760
    Rebate800OrdinaryScanReads756To758.packed Rebate800OrdinaryScanReads758To760.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads758To760.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay760 : WideCertifiedBlock 25000 760 762
    Rebate800OrdinaryScanReads758To760.packed Rebate800OrdinaryScanReads760To762.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads760To762.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay762 : WideCertifiedBlock 25000 762 764
    Rebate800OrdinaryScanReads760To762.packed Rebate800OrdinaryScanReads762To764.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads762To764.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay764 : WideCertifiedBlock 25000 764 766
    Rebate800OrdinaryScanReads762To764.packed Rebate800OrdinaryScanReads764To766.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads764To766.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay766 : WideCertifiedBlock 25000 766 768
    Rebate800OrdinaryScanReads764To766.packed Rebate800OrdinaryScanReads766To768.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads766To768.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay768 : WideCertifiedBlock 25000 768 770
    Rebate800OrdinaryScanReads766To768.packed Rebate800OrdinaryScanReads768To770.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads768To770.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay770 : WideCertifiedBlock 25000 770 772
    Rebate800OrdinaryScanReads768To770.packed Rebate800OrdinaryScanReads770To772.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads770To772.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay772 : WideCertifiedBlock 25000 772 774
    Rebate800OrdinaryScanReads770To772.packed Rebate800OrdinaryScanReads772To774.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads772To774.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay774 : WideCertifiedBlock 25000 774 776
    Rebate800OrdinaryBoundary774.packed Rebate800OrdinaryScanReads774To776.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads774To776.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay776 : WideCertifiedBlock 25000 776 778
    Rebate800OrdinaryScanReads774To776.packed Rebate800OrdinaryScanReads776To778.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads776To778.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay778 : WideCertifiedBlock 25000 778 780
    Rebate800OrdinaryScanReads776To778.packed Rebate800OrdinaryScanReads778To780.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads778To780.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay780 : WideCertifiedBlock 25000 780 782
    Rebate800OrdinaryScanReads778To780.packed Rebate800OrdinaryScanReads780To782.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads780To782.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay782 : WideCertifiedBlock 25000 782 784
    Rebate800OrdinaryScanReads780To782.packed Rebate800OrdinaryScanReads782To784.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads782To784.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay784 : WideCertifiedBlock 25000 784 786
    Rebate800OrdinaryScanReads782To784.packed Rebate800OrdinaryScanReads784To786.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads784To786.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay786 : WideCertifiedBlock 25000 786 788
    Rebate800OrdinaryScanReads784To786.packed Rebate800OrdinaryScanReads786To788.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads786To788.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay788 : WideCertifiedBlock 25000 788 790
    Rebate800OrdinaryScanReads786To788.packed Rebate800OrdinaryScanReads788To790.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads788To790.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay790 : WideCertifiedBlock 25000 790 792
    Rebate800OrdinaryScanReads788To790.packed Rebate800OrdinaryScanReads790To792.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads790To792.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay792 : WideCertifiedBlock 25000 792 794
    Rebate800OrdinaryScanReads790To792.packed Rebate800OrdinaryScanReads792To794.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads792To794.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay794 : WideCertifiedBlock 25000 794 796
    Rebate800OrdinaryScanReads792To794.packed Rebate800OrdinaryScanReads794To796.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads794To796.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay796 : WideCertifiedBlock 25000 796 798
    Rebate800OrdinaryScanReads794To796.packed Rebate800OrdinaryScanReads796To798.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads796To798.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay798 : WideCertifiedBlock 25000 798 800
    Rebate800OrdinaryScanReads796To798.packed Rebate800OrdinaryScanReads798To800.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads798To800.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay800 : WideCertifiedBlock 25000 800 802
    Rebate800OrdinaryScanReads798To800.packed Rebate800OrdinaryScanReads800To802.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads800To802.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay802 : WideCertifiedBlock 25000 802 804
    Rebate800OrdinaryScanReads800To802.packed Rebate800OrdinaryScanReads802To804.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads802To804.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay804 : WideCertifiedBlock 25000 804 806
    Rebate800OrdinaryScanReads802To804.packed Rebate800OrdinaryScanReads804To806.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads804To806.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay806 : WideCertifiedBlock 25000 806 808
    Rebate800OrdinaryBoundary806.packed Rebate800OrdinaryScanReads806To808.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads806To808.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay808 : WideCertifiedBlock 25000 808 810
    Rebate800OrdinaryScanReads806To808.packed Rebate800OrdinaryScanReads808To810.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads808To810.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay810 : WideCertifiedBlock 25000 810 812
    Rebate800OrdinaryScanReads808To810.packed Rebate800OrdinaryScanReads810To812.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads810To812.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay812 : WideCertifiedBlock 25000 812 814
    Rebate800OrdinaryScanReads810To812.packed Rebate800OrdinaryScanReads812To814.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads812To814.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay814 : WideCertifiedBlock 25000 814 816
    Rebate800OrdinaryScanReads812To814.packed Rebate800OrdinaryScanReads814To816.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads814To816.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay816 : WideCertifiedBlock 25000 816 818
    Rebate800OrdinaryScanReads814To816.packed Rebate800OrdinaryScanReads816To818.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads816To818.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay818 : WideCertifiedBlock 25000 818 820
    Rebate800OrdinaryScanReads816To818.packed Rebate800OrdinaryScanReads818To820.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads818To820.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay820 : WideCertifiedBlock 25000 820 822
    Rebate800OrdinaryScanReads818To820.packed Rebate800OrdinaryScanReads820To822.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads820To822.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay822 : WideCertifiedBlock 25000 822 824
    Rebate800OrdinaryScanReads820To822.packed Rebate800OrdinaryScanReads822To824.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads822To824.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay824 : WideCertifiedBlock 25000 824 826
    Rebate800OrdinaryScanReads822To824.packed Rebate800OrdinaryScanReads824To826.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads824To826.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay826 : WideCertifiedBlock 25000 826 828
    Rebate800OrdinaryScanReads824To826.packed Rebate800OrdinaryScanReads826To828.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads826To828.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay828 : WideCertifiedBlock 25000 828 830
    Rebate800OrdinaryScanReads826To828.packed Rebate800OrdinaryScanReads828To830.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads828To830.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay830 : WideCertifiedBlock 25000 830 832
    Rebate800OrdinaryScanReads828To830.packed Rebate800OrdinaryScanReads830To832.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads830To832.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay832 : WideCertifiedBlock 25000 832 834
    Rebate800OrdinaryScanReads830To832.packed Rebate800OrdinaryScanReads832To834.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads832To834.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay834 : WideCertifiedBlock 25000 834 836
    Rebate800OrdinaryScanReads832To834.packed Rebate800OrdinaryScanReads834To836.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads834To836.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay836 : WideCertifiedBlock 25000 836 838
    Rebate800OrdinaryScanReads834To836.packed Rebate800OrdinaryScanReads836To838.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads836To838.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

theorem replay : WideCertifiedBlock 25000 710 838
    Rebate800OrdinaryBoundary710.packed Rebate800OrdinaryScanReads836To838.packed :=
  replay710 |>.append replay712 |>.append replay714 |>.append replay716 |>.append replay718 |>.append replay720 |>.append replay722 |>.append replay724 |>.append replay726 |>.append replay728 |>.append replay730 |>.append replay732 |>.append replay734 |>.append replay736 |>.append replay738 |>.append replay740 |>.append replay742 |>.append replay744 |>.append replay746 |>.append replay748 |>.append replay750 |>.append replay752 |>.append replay754 |>.append replay756 |>.append replay758 |>.append replay760 |>.append replay762 |>.append replay764 |>.append replay766 |>.append replay768 |>.append replay770 |>.append replay772 |>.append replay774 |>.append replay776 |>.append replay778 |>.append replay780 |>.append replay782 |>.append replay784 |>.append replay786 |>.append replay788 |>.append replay790 |>.append replay792 |>.append replay794 |>.append replay796 |>.append replay798 |>.append replay800 |>.append replay802 |>.append replay804 |>.append replay806 |>.append replay808 |>.append replay810 |>.append replay812 |>.append replay814 |>.append replay816 |>.append replay818 |>.append replay820 |>.append replay822 |>.append replay824 |>.append replay826 |>.append replay828 |>.append replay830 |>.append replay832 |>.append replay834 |>.append replay836

end OppermannP2.HalfTerminalQuadratic.Rebate800WideRows.Batch710To838
