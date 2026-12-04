import OppermannP2.HalfTerminalQuadraticRebate800WideStages
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch582To614
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch614To646
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch646To678
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch678To710

namespace OppermannP2.HalfTerminalQuadratic.Rebate800WideRows.Batch582To710
open Rebate800StageReads (routing_checked)
set_option Elab.async false
set_option maxRecDepth 55000
set_option maxHeartbeats 3000000

private theorem replay582 : WideCertifiedBlock 25000 582 584
    Rebate800OrdinaryBoundary582.packed Rebate800OrdinaryScanReads582To584.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads582To584.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay584 : WideCertifiedBlock 25000 584 586
    Rebate800OrdinaryScanReads582To584.packed Rebate800OrdinaryScanReads584To586.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads584To586.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay586 : WideCertifiedBlock 25000 586 588
    Rebate800OrdinaryScanReads584To586.packed Rebate800OrdinaryScanReads586To588.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads586To588.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay588 : WideCertifiedBlock 25000 588 590
    Rebate800OrdinaryScanReads586To588.packed Rebate800OrdinaryScanReads588To590.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads588To590.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay590 : WideCertifiedBlock 25000 590 592
    Rebate800OrdinaryScanReads588To590.packed Rebate800OrdinaryScanReads590To592.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads590To592.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay592 : WideCertifiedBlock 25000 592 594
    Rebate800OrdinaryScanReads590To592.packed Rebate800OrdinaryScanReads592To594.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads592To594.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay594 : WideCertifiedBlock 25000 594 596
    Rebate800OrdinaryScanReads592To594.packed Rebate800OrdinaryScanReads594To596.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads594To596.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay596 : WideCertifiedBlock 25000 596 598
    Rebate800OrdinaryScanReads594To596.packed Rebate800OrdinaryScanReads596To598.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads596To598.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay598 : WideCertifiedBlock 25000 598 600
    Rebate800OrdinaryScanReads596To598.packed Rebate800OrdinaryScanReads598To600.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads598To600.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay600 : WideCertifiedBlock 25000 600 602
    Rebate800OrdinaryScanReads598To600.packed Rebate800OrdinaryScanReads600To602.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads600To602.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay602 : WideCertifiedBlock 25000 602 604
    Rebate800OrdinaryScanReads600To602.packed Rebate800OrdinaryScanReads602To604.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads602To604.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay604 : WideCertifiedBlock 25000 604 606
    Rebate800OrdinaryScanReads602To604.packed Rebate800OrdinaryScanReads604To606.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads604To606.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay606 : WideCertifiedBlock 25000 606 608
    Rebate800OrdinaryScanReads604To606.packed Rebate800OrdinaryScanReads606To608.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads606To608.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay608 : WideCertifiedBlock 25000 608 610
    Rebate800OrdinaryScanReads606To608.packed Rebate800OrdinaryScanReads608To610.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads608To610.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay610 : WideCertifiedBlock 25000 610 612
    Rebate800OrdinaryScanReads608To610.packed Rebate800OrdinaryScanReads610To612.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads610To612.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay612 : WideCertifiedBlock 25000 612 614
    Rebate800OrdinaryScanReads610To612.packed Rebate800OrdinaryScanReads612To614.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads612To614.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay614 : WideCertifiedBlock 25000 614 616
    Rebate800OrdinaryBoundary614.packed Rebate800OrdinaryScanReads614To616.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads614To616.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay616 : WideCertifiedBlock 25000 616 618
    Rebate800OrdinaryScanReads614To616.packed Rebate800OrdinaryScanReads616To618.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads616To618.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay618 : WideCertifiedBlock 25000 618 620
    Rebate800OrdinaryScanReads616To618.packed Rebate800OrdinaryScanReads618To620.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads618To620.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay620 : WideCertifiedBlock 25000 620 622
    Rebate800OrdinaryScanReads618To620.packed Rebate800OrdinaryScanReads620To622.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads620To622.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay622 : WideCertifiedBlock 25000 622 624
    Rebate800OrdinaryScanReads620To622.packed Rebate800OrdinaryScanReads622To624.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads622To624.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay624 : WideCertifiedBlock 25000 624 626
    Rebate800OrdinaryScanReads622To624.packed Rebate800OrdinaryScanReads624To626.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads624To626.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay626 : WideCertifiedBlock 25000 626 628
    Rebate800OrdinaryScanReads624To626.packed Rebate800OrdinaryScanReads626To628.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads626To628.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay628 : WideCertifiedBlock 25000 628 630
    Rebate800OrdinaryScanReads626To628.packed Rebate800OrdinaryScanReads628To630.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads628To630.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay630 : WideCertifiedBlock 25000 630 632
    Rebate800OrdinaryScanReads628To630.packed Rebate800OrdinaryScanReads630To632.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads630To632.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay632 : WideCertifiedBlock 25000 632 634
    Rebate800OrdinaryScanReads630To632.packed Rebate800OrdinaryScanReads632To634.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads632To634.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay634 : WideCertifiedBlock 25000 634 636
    Rebate800OrdinaryScanReads632To634.packed Rebate800OrdinaryScanReads634To636.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads634To636.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay636 : WideCertifiedBlock 25000 636 638
    Rebate800OrdinaryScanReads634To636.packed Rebate800OrdinaryScanReads636To638.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads636To638.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay638 : WideCertifiedBlock 25000 638 640
    Rebate800OrdinaryScanReads636To638.packed Rebate800OrdinaryScanReads638To640.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads638To640.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay640 : WideCertifiedBlock 25000 640 642
    Rebate800OrdinaryScanReads638To640.packed Rebate800OrdinaryScanReads640To642.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads640To642.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay642 : WideCertifiedBlock 25000 642 644
    Rebate800OrdinaryScanReads640To642.packed Rebate800OrdinaryScanReads642To644.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads642To644.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay644 : WideCertifiedBlock 25000 644 646
    Rebate800OrdinaryScanReads642To644.packed Rebate800OrdinaryScanReads644To646.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads644To646.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay646 : WideCertifiedBlock 25000 646 648
    Rebate800OrdinaryBoundary646.packed Rebate800OrdinaryScanReads646To648.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads646To648.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay648 : WideCertifiedBlock 25000 648 650
    Rebate800OrdinaryScanReads646To648.packed Rebate800OrdinaryScanReads648To650.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads648To650.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay650 : WideCertifiedBlock 25000 650 652
    Rebate800OrdinaryScanReads648To650.packed Rebate800OrdinaryScanReads650To652.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads650To652.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay652 : WideCertifiedBlock 25000 652 654
    Rebate800OrdinaryScanReads650To652.packed Rebate800OrdinaryScanReads652To654.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads652To654.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay654 : WideCertifiedBlock 25000 654 656
    Rebate800OrdinaryScanReads652To654.packed Rebate800OrdinaryScanReads654To656.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads654To656.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay656 : WideCertifiedBlock 25000 656 658
    Rebate800OrdinaryScanReads654To656.packed Rebate800OrdinaryScanReads656To658.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads656To658.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay658 : WideCertifiedBlock 25000 658 660
    Rebate800OrdinaryScanReads656To658.packed Rebate800OrdinaryScanReads658To660.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads658To660.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay660 : WideCertifiedBlock 25000 660 662
    Rebate800OrdinaryScanReads658To660.packed Rebate800OrdinaryScanReads660To662.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads660To662.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay662 : WideCertifiedBlock 25000 662 664
    Rebate800OrdinaryScanReads660To662.packed Rebate800OrdinaryScanReads662To664.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads662To664.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay664 : WideCertifiedBlock 25000 664 666
    Rebate800OrdinaryScanReads662To664.packed Rebate800OrdinaryScanReads664To666.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads664To666.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay666 : WideCertifiedBlock 25000 666 668
    Rebate800OrdinaryScanReads664To666.packed Rebate800OrdinaryScanReads666To668.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads666To668.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay668 : WideCertifiedBlock 25000 668 670
    Rebate800OrdinaryScanReads666To668.packed Rebate800OrdinaryScanReads668To670.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads668To670.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay670 : WideCertifiedBlock 25000 670 672
    Rebate800OrdinaryScanReads668To670.packed Rebate800OrdinaryScanReads670To672.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads670To672.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay672 : WideCertifiedBlock 25000 672 674
    Rebate800OrdinaryScanReads670To672.packed Rebate800OrdinaryScanReads672To674.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads672To674.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay674 : WideCertifiedBlock 25000 674 676
    Rebate800OrdinaryScanReads672To674.packed Rebate800OrdinaryScanReads674To676.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads674To676.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay676 : WideCertifiedBlock 25000 676 678
    Rebate800OrdinaryScanReads674To676.packed Rebate800OrdinaryScanReads676To678.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads676To678.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay678 : WideCertifiedBlock 25000 678 680
    Rebate800OrdinaryBoundary678.packed Rebate800OrdinaryScanReads678To680.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads678To680.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay680 : WideCertifiedBlock 25000 680 682
    Rebate800OrdinaryScanReads678To680.packed Rebate800OrdinaryScanReads680To682.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads680To682.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay682 : WideCertifiedBlock 25000 682 684
    Rebate800OrdinaryScanReads680To682.packed Rebate800OrdinaryScanReads682To684.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads682To684.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay684 : WideCertifiedBlock 25000 684 686
    Rebate800OrdinaryScanReads682To684.packed Rebate800OrdinaryScanReads684To686.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads684To686.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay686 : WideCertifiedBlock 25000 686 688
    Rebate800OrdinaryScanReads684To686.packed Rebate800OrdinaryScanReads686To688.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads686To688.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay688 : WideCertifiedBlock 25000 688 690
    Rebate800OrdinaryScanReads686To688.packed Rebate800OrdinaryScanReads688To690.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads688To690.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay690 : WideCertifiedBlock 25000 690 692
    Rebate800OrdinaryScanReads688To690.packed Rebate800OrdinaryScanReads690To692.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads690To692.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay692 : WideCertifiedBlock 25000 692 694
    Rebate800OrdinaryScanReads690To692.packed Rebate800OrdinaryScanReads692To694.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads692To694.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay694 : WideCertifiedBlock 25000 694 696
    Rebate800OrdinaryScanReads692To694.packed Rebate800OrdinaryScanReads694To696.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads694To696.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay696 : WideCertifiedBlock 25000 696 698
    Rebate800OrdinaryScanReads694To696.packed Rebate800OrdinaryScanReads696To698.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads696To698.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay698 : WideCertifiedBlock 25000 698 700
    Rebate800OrdinaryScanReads696To698.packed Rebate800OrdinaryScanReads698To700.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads698To700.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay700 : WideCertifiedBlock 25000 700 702
    Rebate800OrdinaryScanReads698To700.packed Rebate800OrdinaryScanReads700To702.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads700To702.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay702 : WideCertifiedBlock 25000 702 704
    Rebate800OrdinaryScanReads700To702.packed Rebate800OrdinaryScanReads702To704.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads702To704.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay704 : WideCertifiedBlock 25000 704 706
    Rebate800OrdinaryScanReads702To704.packed Rebate800OrdinaryScanReads704To706.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads704To706.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay706 : WideCertifiedBlock 25000 706 708
    Rebate800OrdinaryScanReads704To706.packed Rebate800OrdinaryScanReads706To708.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads706To708.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay708 : WideCertifiedBlock 25000 708 710
    Rebate800OrdinaryScanReads706To708.packed Rebate800OrdinaryScanReads708To710.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads708To710.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

theorem replay : WideCertifiedBlock 25000 582 710
    Rebate800OrdinaryBoundary582.packed Rebate800OrdinaryScanReads708To710.packed :=
  replay582 |>.append replay584 |>.append replay586 |>.append replay588 |>.append replay590 |>.append replay592 |>.append replay594 |>.append replay596 |>.append replay598 |>.append replay600 |>.append replay602 |>.append replay604 |>.append replay606 |>.append replay608 |>.append replay610 |>.append replay612 |>.append replay614 |>.append replay616 |>.append replay618 |>.append replay620 |>.append replay622 |>.append replay624 |>.append replay626 |>.append replay628 |>.append replay630 |>.append replay632 |>.append replay634 |>.append replay636 |>.append replay638 |>.append replay640 |>.append replay642 |>.append replay644 |>.append replay646 |>.append replay648 |>.append replay650 |>.append replay652 |>.append replay654 |>.append replay656 |>.append replay658 |>.append replay660 |>.append replay662 |>.append replay664 |>.append replay666 |>.append replay668 |>.append replay670 |>.append replay672 |>.append replay674 |>.append replay676 |>.append replay678 |>.append replay680 |>.append replay682 |>.append replay684 |>.append replay686 |>.append replay688 |>.append replay690 |>.append replay692 |>.append replay694 |>.append replay696 |>.append replay698 |>.append replay700 |>.append replay702 |>.append replay704 |>.append replay706 |>.append replay708

end OppermannP2.HalfTerminalQuadratic.Rebate800WideRows.Batch582To710
