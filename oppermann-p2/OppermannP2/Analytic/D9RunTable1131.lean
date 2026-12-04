import OppermannP2.Analytic.D9RunTable1131P0

import OppermannP2.Analytic.D9RunTable1131P1

import OppermannP2.Analytic.D9RunTable1131P2

import OppermannP2.Analytic.D9RunTable1131P3

import OppermannP2.Analytic.D9RunTable1131P4

import OppermannP2.Analytic.D9RunTable1131P5

import OppermannP2.Analytic.D9RunTable1131P6

import OppermannP2.Analytic.D9RunTable1131P7

import OppermannP2.Analytic.D9RunTable1131P8

import OppermannP2.Analytic.D9RunTable1131P9

import OppermannP2.Analytic.D9RunTable1131P10

import OppermannP2.Analytic.D9RunTable1131P11

import OppermannP2.Analytic.D9RunTable1131P12

import OppermannP2.Analytic.D9RunTable1131P13

import OppermannP2.Analytic.D9RunTable1131P14

import OppermannP2.Analytic.D9RunTable1131P15

import OppermannP2.Analytic.D9RunTable1131P16

import OppermannP2.Analytic.D9RunTable1131P17

import OppermannP2.Analytic.D9RunTable1131P18

import OppermannP2.Analytic.D9RunTable1131P19

import OppermannP2.Analytic.D9RunTable1131P20

import OppermannP2.Analytic.D9RunTable1131P21

import OppermannP2.Analytic.D9RunTable1131P22

import OppermannP2.Analytic.D9RunTable1131P23

import OppermannP2.Analytic.D9RunTable1131P24

import OppermannP2.Analytic.D9RunTable1131P25

import OppermannP2.Analytic.D9RunTable1131P26

import OppermannP2.Analytic.D9RunTable1131P27

import OppermannP2.Analytic.D9RunTable1131P28

import OppermannP2.Analytic.D9RunTable1131P29

import OppermannP2.Analytic.D9RunTable1131P30

import OppermannP2.Analytic.D9RunTable1131P31

import OppermannP2.Analytic.D9RunTable1131P32

import OppermannP2.Analytic.D9RunTable1131P33

import OppermannP2.Analytic.D9RunTable1131P34

import OppermannP2.Analytic.D9RunTable1131P35

namespace OppermannP2.D9Terminal.H1131

open Finset Real BrunBudget D9CoarseProfile

open BrunMarkedAdapter (sieveSign)

open HighMarkedRosser (upperModuli weight)

open HalfTable (halfTableVolume)

open LegendreP2.DyadicPrimeMass (Theta4)

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem checkedThrough0 : checkRuns 114 12=true := checked_run_part0

private theorem paidThrough0 : (∑ i∈Ico 114 126,runSpatial i)=389353358 := paid_run_part0

private theorem checkedThrough1 : checkRuns 114 24=true := join_run_checks checkedThrough0 checked_run_part1

private theorem paidThrough1 : (∑ i∈Ico 114 138,runSpatial i)=789160292 := @join_run_cost 114 126 138 389353358 399806934 (by decide) (by decide) paidThrough0 paid_run_part1

private theorem checkedThrough2 : checkRuns 114 36=true := join_run_checks checkedThrough1 checked_run_part2

private theorem paidThrough2 : (∑ i∈Ico 114 150,runSpatial i)=1180905571 := @join_run_cost 114 138 150 789160292 391745279 (by decide) (by decide) paidThrough1 paid_run_part2

private theorem checkedThrough3 : checkRuns 114 48=true := join_run_checks checkedThrough2 checked_run_part3

private theorem paidThrough3 : (∑ i∈Ico 114 162,runSpatial i)=1565715904 := @join_run_cost 114 150 162 1180905571 384810333 (by decide) (by decide) paidThrough2 paid_run_part3

private theorem checkedThrough4 : checkRuns 114 60=true := join_run_checks checkedThrough3 checked_run_part4

private theorem paidThrough4 : (∑ i∈Ico 114 174,runSpatial i)=2033471374 := @join_run_cost 114 162 174 1565715904 467755470 (by decide) (by decide) paidThrough3 paid_run_part4

private theorem checkedThrough5 : checkRuns 114 72=true := join_run_checks checkedThrough4 checked_run_part5

private theorem paidThrough5 : (∑ i∈Ico 114 186,runSpatial i)=2743836834 := @join_run_cost 114 174 186 2033471374 710365460 (by decide) (by decide) paidThrough4 paid_run_part5

private theorem checkedThrough6 : checkRuns 114 84=true := join_run_checks checkedThrough5 checked_run_part6

private theorem paidThrough6 : (∑ i∈Ico 114 198,runSpatial i)=3728973768 := @join_run_cost 114 186 198 2743836834 985136934 (by decide) (by decide) paidThrough5 paid_run_part6

private theorem checkedThrough7 : checkRuns 114 96=true := join_run_checks checkedThrough6 checked_run_part7

private theorem paidThrough7 : (∑ i∈Ico 114 210,runSpatial i)=4872782704 := @join_run_cost 114 198 210 3728973768 1143808936 (by decide) (by decide) paidThrough6 paid_run_part7

private theorem checkedThrough8 : checkRuns 114 108=true := join_run_checks checkedThrough7 checked_run_part8

private theorem paidThrough8 : (∑ i∈Ico 114 222,runSpatial i)=6167520579 := @join_run_cost 114 210 222 4872782704 1294737875 (by decide) (by decide) paidThrough7 paid_run_part8

private theorem checkedThrough9 : checkRuns 114 120=true := join_run_checks checkedThrough8 checked_run_part9

private theorem paidThrough9 : (∑ i∈Ico 114 234,runSpatial i)=7742131861 := @join_run_cost 114 222 234 6167520579 1574611282 (by decide) (by decide) paidThrough8 paid_run_part9

private theorem checkedThrough10 : checkRuns 114 132=true := join_run_checks checkedThrough9 checked_run_part10

private theorem paidThrough10 : (∑ i∈Ico 114 246,runSpatial i)=9662107933 := @join_run_cost 114 234 246 7742131861 1919976072 (by decide) (by decide) paidThrough9 paid_run_part10

private theorem checkedThrough11 : checkRuns 114 144=true := join_run_checks checkedThrough10 checked_run_part11

private theorem paidThrough11 : (∑ i∈Ico 114 258,runSpatial i)=11930517362 := @join_run_cost 114 246 258 9662107933 2268409429 (by decide) (by decide) paidThrough10 paid_run_part11

private theorem checkedThrough12 : checkRuns 114 156=true := join_run_checks checkedThrough11 checked_run_part12

private theorem paidThrough12 : (∑ i∈Ico 114 270,runSpatial i)=14618965714 := @join_run_cost 114 258 270 11930517362 2688448352 (by decide) (by decide) paidThrough11 paid_run_part12

private theorem checkedThrough13 : checkRuns 114 168=true := join_run_checks checkedThrough12 checked_run_part13

private theorem paidThrough13 : (∑ i∈Ico 114 282,runSpatial i)=17803908310 := @join_run_cost 114 270 282 14618965714 3184942596 (by decide) (by decide) paidThrough12 paid_run_part13

private theorem checkedThrough14 : checkRuns 114 180=true := join_run_checks checkedThrough13 checked_run_part14

private theorem paidThrough14 : (∑ i∈Ico 114 294,runSpatial i)=20987413832 := @join_run_cost 114 282 294 17803908310 3183505522 (by decide) (by decide) paidThrough13 paid_run_part14

private theorem checkedThrough15 : checkRuns 114 192=true := join_run_checks checkedThrough14 checked_run_part15

private theorem paidThrough15 : (∑ i∈Ico 114 306,runSpatial i)=24475102460 := @join_run_cost 114 294 306 20987413832 3487688628 (by decide) (by decide) paidThrough14 paid_run_part15

private theorem checkedThrough16 : checkRuns 114 204=true := join_run_checks checkedThrough15 checked_run_part16

private theorem paidThrough16 : (∑ i∈Ico 114 318,runSpatial i)=27274053376 := @join_run_cost 114 306 318 24475102460 2798950916 (by decide) (by decide) paidThrough15 paid_run_part16

private theorem checkedThrough17 : checkRuns 114 216=true := join_run_checks checkedThrough16 checked_run_part17

private theorem paidThrough17 : (∑ i∈Ico 114 330,runSpatial i)=29990587761 := @join_run_cost 114 318 330 27274053376 2716534385 (by decide) (by decide) paidThrough16 paid_run_part17

private theorem checkedThrough18 : checkRuns 114 228=true := join_run_checks checkedThrough17 checked_run_part18

private theorem paidThrough18 : (∑ i∈Ico 114 342,runSpatial i)=32522588751 := @join_run_cost 114 330 342 29990587761 2532000990 (by decide) (by decide) paidThrough17 paid_run_part18

private theorem checkedThrough19 : checkRuns 114 240=true := join_run_checks checkedThrough18 checked_run_part19

private theorem paidThrough19 : (∑ i∈Ico 114 354,runSpatial i)=35077490597 := @join_run_cost 114 342 354 32522588751 2554901846 (by decide) (by decide) paidThrough18 paid_run_part19

private theorem checkedThrough20 : checkRuns 114 252=true := join_run_checks checkedThrough19 checked_run_part20

private theorem paidThrough20 : (∑ i∈Ico 114 366,runSpatial i)=37443929299 := @join_run_cost 114 354 366 35077490597 2366438702 (by decide) (by decide) paidThrough19 paid_run_part20

private theorem checkedThrough21 : checkRuns 114 264=true := join_run_checks checkedThrough20 checked_run_part21

private theorem paidThrough21 : (∑ i∈Ico 114 378,runSpatial i)=39732371443 := @join_run_cost 114 366 378 37443929299 2288442144 (by decide) (by decide) paidThrough20 paid_run_part21

private theorem checkedThrough22 : checkRuns 114 276=true := join_run_checks checkedThrough21 checked_run_part22

private theorem paidThrough22 : (∑ i∈Ico 114 390,runSpatial i)=42038742717 := @join_run_cost 114 378 390 39732371443 2306371274 (by decide) (by decide) paidThrough21 paid_run_part22

private theorem checkedThrough23 : checkRuns 114 288=true := join_run_checks checkedThrough22 checked_run_part23

private theorem paidThrough23 : (∑ i∈Ico 114 402,runSpatial i)=44383946483 := @join_run_cost 114 390 402 42038742717 2345203766 (by decide) (by decide) paidThrough22 paid_run_part23

private theorem checkedThrough24 : checkRuns 114 300=true := join_run_checks checkedThrough23 checked_run_part24

private theorem paidThrough24 : (∑ i∈Ico 114 414,runSpatial i)=46610258822 := @join_run_cost 114 402 414 44383946483 2226312339 (by decide) (by decide) paidThrough23 paid_run_part24

private theorem checkedThrough25 : checkRuns 114 312=true := join_run_checks checkedThrough24 checked_run_part25

private theorem paidThrough25 : (∑ i∈Ico 114 426,runSpatial i)=48752619859 := @join_run_cost 114 414 426 46610258822 2142361037 (by decide) (by decide) paidThrough24 paid_run_part25

private theorem checkedThrough26 : checkRuns 114 324=true := join_run_checks checkedThrough25 checked_run_part26

private theorem paidThrough26 : (∑ i∈Ico 114 438,runSpatial i)=50857079360 := @join_run_cost 114 426 438 48752619859 2104459501 (by decide) (by decide) paidThrough25 paid_run_part26

private theorem checkedThrough27 : checkRuns 114 336=true := join_run_checks checkedThrough26 checked_run_part27

private theorem paidThrough27 : (∑ i∈Ico 114 450,runSpatial i)=52796511936 := @join_run_cost 114 438 450 50857079360 1939432576 (by decide) (by decide) paidThrough26 paid_run_part27

private theorem checkedThrough28 : checkRuns 114 348=true := join_run_checks checkedThrough27 checked_run_part28

private theorem paidThrough28 : (∑ i∈Ico 114 462,runSpatial i)=55014771815 := @join_run_cost 114 450 462 52796511936 2218259879 (by decide) (by decide) paidThrough27 paid_run_part28

private theorem checkedThrough29 : checkRuns 114 360=true := join_run_checks checkedThrough28 checked_run_part29

private theorem paidThrough29 : (∑ i∈Ico 114 474,runSpatial i)=57764185727 := @join_run_cost 114 462 474 55014771815 2749413912 (by decide) (by decide) paidThrough28 paid_run_part29

private theorem checkedThrough30 : checkRuns 114 372=true := join_run_checks checkedThrough29 checked_run_part30

private theorem paidThrough30 : (∑ i∈Ico 114 486,runSpatial i)=61364497517 := @join_run_cost 114 474 486 57764185727 3600311790 (by decide) (by decide) paidThrough29 paid_run_part30

private theorem checkedThrough31 : checkRuns 114 384=true := join_run_checks checkedThrough30 checked_run_part31

private theorem paidThrough31 : (∑ i∈Ico 114 498,runSpatial i)=65307687105 := @join_run_cost 114 486 498 61364497517 3943189588 (by decide) (by decide) paidThrough30 paid_run_part31

private theorem checkedThrough32 : checkRuns 114 396=true := join_run_checks checkedThrough31 checked_run_part32

private theorem paidThrough32 : (∑ i∈Ico 114 510,runSpatial i)=70042012282 := @join_run_cost 114 498 510 65307687105 4734325177 (by decide) (by decide) paidThrough31 paid_run_part32

private theorem checkedThrough33 : checkRuns 114 408=true := join_run_checks checkedThrough32 checked_run_part33

private theorem paidThrough33 : (∑ i∈Ico 114 522,runSpatial i)=76325745805 := @join_run_cost 114 510 522 70042012282 6283733523 (by decide) (by decide) paidThrough32 paid_run_part33

private theorem checkedThrough34 : checkRuns 114 420=true := join_run_checks checkedThrough33 checked_run_part34

private theorem paidThrough34 : (∑ i∈Ico 114 534,runSpatial i)=85041774102 := @join_run_cost 114 522 534 76325745805 8716028297 (by decide) (by decide) paidThrough33 paid_run_part34

private theorem checkedThrough35 : checkRuns 114 423=true := join_run_checks checkedThrough34 checked_run_part35

private theorem paidThrough35 : (∑ i∈Ico 114 537,runSpatial i)=87989042726 := @join_run_cost 114 534 537 85041774102 2947268624 (by decide) (by decide) paidThrough34 paid_run_part35

theorem runSpatial_total : (∑ i∈Ico 114 537,runSpatial i)=87989042726 := paidThrough35

theorem runSpatial_sound {n A i : ℕ} (theta : Theta4) (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^4524≤(n^2+2*n)^4) (hi : i∈Ico 114 537) :
    |halfTentRectangle n A (upperModuli 457 (level i)) (primesInBit anchor i) sieveSign (weight anchor.mark)| ≤
      value (runSpatial i)*halfTableVolume n 457 := by
  have inside : i∈List.range' 114 423 := List.mem_range'_1.mpr (mem_Ico.mp hi)
  have checked_i : runChecked i := of_decide_eq_true (List.all_eq_true.mp checkedThrough35 i inside)
  apply RunReceipt.spatialWord_sound Registry1119Through1156.checked Registry1119Through1156.lookup physicalProfile checked_i.2
    theta (by decide) (show i∈anchor.bits from hi) checked_i.1 hn side height
  intro r hr
  have levelLarge : 9 ≤ level i := checked_i.1
  have live : r < (level i+3)/4-2 := by unfold lastBit at hr; omega
  have supported := modulus_count anchor (by decide) live (by omega : level i≤4*((level i+3)/4))
    physicalProfile (fun _ low high => physical_support theta low high (profile_level_fit i))
  exact supported

#print axioms runSpatial_total
#print axioms runSpatial_sound

end OppermannP2.D9Terminal.H1131
