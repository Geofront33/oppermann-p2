import OppermannP2.Analytic.D9RunTable1144P0

import OppermannP2.Analytic.D9RunTable1144P1

import OppermannP2.Analytic.D9RunTable1144P2

import OppermannP2.Analytic.D9RunTable1144P3

import OppermannP2.Analytic.D9RunTable1144P4

import OppermannP2.Analytic.D9RunTable1144P5

import OppermannP2.Analytic.D9RunTable1144P6

import OppermannP2.Analytic.D9RunTable1144P7

import OppermannP2.Analytic.D9RunTable1144P8

import OppermannP2.Analytic.D9RunTable1144P9

import OppermannP2.Analytic.D9RunTable1144P10

import OppermannP2.Analytic.D9RunTable1144P11

import OppermannP2.Analytic.D9RunTable1144P12

import OppermannP2.Analytic.D9RunTable1144P13

import OppermannP2.Analytic.D9RunTable1144P14

import OppermannP2.Analytic.D9RunTable1144P15

import OppermannP2.Analytic.D9RunTable1144P16

import OppermannP2.Analytic.D9RunTable1144P17

import OppermannP2.Analytic.D9RunTable1144P18

import OppermannP2.Analytic.D9RunTable1144P19

import OppermannP2.Analytic.D9RunTable1144P20

import OppermannP2.Analytic.D9RunTable1144P21

import OppermannP2.Analytic.D9RunTable1144P22

import OppermannP2.Analytic.D9RunTable1144P23

import OppermannP2.Analytic.D9RunTable1144P24

import OppermannP2.Analytic.D9RunTable1144P25

import OppermannP2.Analytic.D9RunTable1144P26

import OppermannP2.Analytic.D9RunTable1144P27

import OppermannP2.Analytic.D9RunTable1144P28

import OppermannP2.Analytic.D9RunTable1144P29

import OppermannP2.Analytic.D9RunTable1144P30

import OppermannP2.Analytic.D9RunTable1144P31

import OppermannP2.Analytic.D9RunTable1144P32

import OppermannP2.Analytic.D9RunTable1144P33

import OppermannP2.Analytic.D9RunTable1144P34

import OppermannP2.Analytic.D9RunTable1144P35

namespace OppermannP2.D9Terminal.H1144

open Finset Real BrunBudget D9CoarseProfile

open BrunMarkedAdapter (sieveSign)

open HighMarkedRosser (upperModuli weight)

open HalfTable (halfTableVolume)

open LegendreP2.DyadicPrimeMass (Theta4)

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem checkedThrough0 : checkRuns 115 12=true := checked_run_part0

private theorem paidThrough0 : (∑ i∈Ico 115 127,runSpatial i)=393711532 := paid_run_part0

private theorem checkedThrough1 : checkRuns 115 24=true := join_run_checks checkedThrough0 checked_run_part1

private theorem paidThrough1 : (∑ i∈Ico 115 139,runSpatial i)=792137304 := @join_run_cost 115 127 139 393711532 398425772 (by decide) (by decide) paidThrough0 paid_run_part1

private theorem checkedThrough2 : checkRuns 115 36=true := join_run_checks checkedThrough1 checked_run_part2

private theorem paidThrough2 : (∑ i∈Ico 115 151,runSpatial i)=1182558674 := @join_run_cost 115 139 151 792137304 390421370 (by decide) (by decide) paidThrough1 paid_run_part2

private theorem checkedThrough3 : checkRuns 115 48=true := join_run_checks checkedThrough2 checked_run_part3

private theorem paidThrough3 : (∑ i∈Ico 115 163,runSpatial i)=1566069905 := @join_run_cost 115 151 163 1182558674 383511231 (by decide) (by decide) paidThrough2 paid_run_part3

private theorem checkedThrough4 : checkRuns 115 60=true := join_run_checks checkedThrough3 checked_run_part4

private theorem paidThrough4 : (∑ i∈Ico 115 175,runSpatial i)=1950588753 := @join_run_cost 115 163 175 1566069905 384518848 (by decide) (by decide) paidThrough3 paid_run_part4

private theorem checkedThrough5 : checkRuns 115 72=true := join_run_checks checkedThrough4 checked_run_part5

private theorem paidThrough5 : (∑ i∈Ico 115 187,runSpatial i)=2623706205 := @join_run_cost 115 175 187 1950588753 673117452 (by decide) (by decide) paidThrough4 paid_run_part5

private theorem checkedThrough6 : checkRuns 115 84=true := join_run_checks checkedThrough5 checked_run_part6

private theorem paidThrough6 : (∑ i∈Ico 115 199,runSpatial i)=3563750521 := @join_run_cost 115 187 199 2623706205 940044316 (by decide) (by decide) paidThrough5 paid_run_part6

private theorem checkedThrough7 : checkRuns 115 96=true := join_run_checks checkedThrough6 checked_run_part7

private theorem paidThrough7 : (∑ i∈Ico 115 211,runSpatial i)=4613294806 := @join_run_cost 115 199 211 3563750521 1049544285 (by decide) (by decide) paidThrough6 paid_run_part7

private theorem checkedThrough8 : checkRuns 115 108=true := join_run_checks checkedThrough7 checked_run_part8

private theorem paidThrough8 : (∑ i∈Ico 115 223,runSpatial i)=5942501130 := @join_run_cost 115 211 223 4613294806 1329206324 (by decide) (by decide) paidThrough7 paid_run_part8

private theorem checkedThrough9 : checkRuns 115 120=true := join_run_checks checkedThrough8 checked_run_part9

private theorem paidThrough9 : (∑ i∈Ico 115 235,runSpatial i)=7498511093 := @join_run_cost 115 223 235 5942501130 1556009963 (by decide) (by decide) paidThrough8 paid_run_part9

private theorem checkedThrough10 : checkRuns 115 132=true := join_run_checks checkedThrough9 checked_run_part10

private theorem paidThrough10 : (∑ i∈Ico 115 247,runSpatial i)=9323890859 := @join_run_cost 115 235 247 7498511093 1825379766 (by decide) (by decide) paidThrough9 paid_run_part10

private theorem checkedThrough11 : checkRuns 115 144=true := join_run_checks checkedThrough10 checked_run_part11

private theorem paidThrough11 : (∑ i∈Ico 115 259,runSpatial i)=11400250443 := @join_run_cost 115 247 259 9323890859 2076359584 (by decide) (by decide) paidThrough10 paid_run_part11

private theorem checkedThrough12 : checkRuns 115 156=true := join_run_checks checkedThrough11 checked_run_part12

private theorem paidThrough12 : (∑ i∈Ico 115 271,runSpatial i)=13954250538 := @join_run_cost 115 259 271 11400250443 2554000095 (by decide) (by decide) paidThrough11 paid_run_part12

private theorem checkedThrough13 : checkRuns 115 168=true := join_run_checks checkedThrough12 checked_run_part13

private theorem paidThrough13 : (∑ i∈Ico 115 283,runSpatial i)=17098816310 := @join_run_cost 115 271 283 13954250538 3144565772 (by decide) (by decide) paidThrough12 paid_run_part13

private theorem checkedThrough14 : checkRuns 115 180=true := join_run_checks checkedThrough13 checked_run_part14

private theorem paidThrough14 : (∑ i∈Ico 115 295,runSpatial i)=20265436284 := @join_run_cost 115 283 295 17098816310 3166619974 (by decide) (by decide) paidThrough13 paid_run_part14

private theorem checkedThrough15 : checkRuns 115 192=true := join_run_checks checkedThrough14 checked_run_part15

private theorem paidThrough15 : (∑ i∈Ico 115 307,runSpatial i)=23516324579 := @join_run_cost 115 295 307 20265436284 3250888295 (by decide) (by decide) paidThrough14 paid_run_part15

private theorem checkedThrough16 : checkRuns 115 204=true := join_run_checks checkedThrough15 checked_run_part16

private theorem paidThrough16 : (∑ i∈Ico 115 319,runSpatial i)=26441833736 := @join_run_cost 115 307 319 23516324579 2925509157 (by decide) (by decide) paidThrough15 paid_run_part16

private theorem checkedThrough17 : checkRuns 115 216=true := join_run_checks checkedThrough16 checked_run_part17

private theorem paidThrough17 : (∑ i∈Ico 115 331,runSpatial i)=28986254112 := @join_run_cost 115 319 331 26441833736 2544420376 (by decide) (by decide) paidThrough16 paid_run_part17

private theorem checkedThrough18 : checkRuns 115 228=true := join_run_checks checkedThrough17 checked_run_part18

private theorem paidThrough18 : (∑ i∈Ico 115 343,runSpatial i)=31366679968 := @join_run_cost 115 331 343 28986254112 2380425856 (by decide) (by decide) paidThrough17 paid_run_part18

private theorem checkedThrough19 : checkRuns 115 240=true := join_run_checks checkedThrough18 checked_run_part19

private theorem paidThrough19 : (∑ i∈Ico 115 355,runSpatial i)=33882969153 := @join_run_cost 115 343 355 31366679968 2516289185 (by decide) (by decide) paidThrough18 paid_run_part19

private theorem checkedThrough20 : checkRuns 115 252=true := join_run_checks checkedThrough19 checked_run_part20

private theorem paidThrough20 : (∑ i∈Ico 115 367,runSpatial i)=36217491505 := @join_run_cost 115 355 367 33882969153 2334522352 (by decide) (by decide) paidThrough19 paid_run_part20

private theorem checkedThrough21 : checkRuns 115 264=true := join_run_checks checkedThrough20 checked_run_part21

private theorem paidThrough21 : (∑ i∈Ico 115 379,runSpatial i)=38588602521 := @join_run_cost 115 367 379 36217491505 2371111016 (by decide) (by decide) paidThrough20 paid_run_part21

private theorem checkedThrough22 : checkRuns 115 276=true := join_run_checks checkedThrough21 checked_run_part22

private theorem paidThrough22 : (∑ i∈Ico 115 391,runSpatial i)=40756525134 := @join_run_cost 115 379 391 38588602521 2167922613 (by decide) (by decide) paidThrough21 paid_run_part22

private theorem checkedThrough23 : checkRuns 115 288=true := join_run_checks checkedThrough22 checked_run_part23

private theorem paidThrough23 : (∑ i∈Ico 115 403,runSpatial i)=43073084402 := @join_run_cost 115 391 403 40756525134 2316559268 (by decide) (by decide) paidThrough22 paid_run_part23

private theorem checkedThrough24 : checkRuns 115 300=true := join_run_checks checkedThrough23 checked_run_part24

private theorem paidThrough24 : (∑ i∈Ico 115 415,runSpatial i)=45282182739 := @join_run_cost 115 403 415 43073084402 2209098337 (by decide) (by decide) paidThrough23 paid_run_part24

private theorem checkedThrough25 : checkRuns 115 312=true := join_run_checks checkedThrough24 checked_run_part25

private theorem paidThrough25 : (∑ i∈Ico 115 427,runSpatial i)=47404569545 := @join_run_cost 115 415 427 45282182739 2122386806 (by decide) (by decide) paidThrough24 paid_run_part25

private theorem checkedThrough26 : checkRuns 115 324=true := join_run_checks checkedThrough25 checked_run_part26

private theorem paidThrough26 : (∑ i∈Ico 115 439,runSpatial i)=49420523932 := @join_run_cost 115 427 439 47404569545 2015954387 (by decide) (by decide) paidThrough25 paid_run_part26

private theorem checkedThrough27 : checkRuns 115 336=true := join_run_checks checkedThrough26 checked_run_part27

private theorem paidThrough27 : (∑ i∈Ico 115 451,runSpatial i)=51420420156 := @join_run_cost 115 439 451 49420523932 1999896224 (by decide) (by decide) paidThrough26 paid_run_part27

private theorem checkedThrough28 : checkRuns 115 348=true := join_run_checks checkedThrough27 checked_run_part28

private theorem paidThrough28 : (∑ i∈Ico 115 463,runSpatial i)=53365174414 := @join_run_cost 115 451 463 51420420156 1944754258 (by decide) (by decide) paidThrough27 paid_run_part28

private theorem checkedThrough29 : checkRuns 115 360=true := join_run_checks checkedThrough28 checked_run_part29

private theorem paidThrough29 : (∑ i∈Ico 115 475,runSpatial i)=56036294139 := @join_run_cost 115 463 475 53365174414 2671119725 (by decide) (by decide) paidThrough28 paid_run_part29

private theorem checkedThrough30 : checkRuns 115 372=true := join_run_checks checkedThrough29 checked_run_part30

private theorem paidThrough30 : (∑ i∈Ico 115 487,runSpatial i)=59229800740 := @join_run_cost 115 475 487 56036294139 3193506601 (by decide) (by decide) paidThrough29 paid_run_part30

private theorem checkedThrough31 : checkRuns 115 384=true := join_run_checks checkedThrough30 checked_run_part31

private theorem paidThrough31 : (∑ i∈Ico 115 499,runSpatial i)=62734649680 := @join_run_cost 115 487 499 59229800740 3504848940 (by decide) (by decide) paidThrough30 paid_run_part31

private theorem checkedThrough32 : checkRuns 115 396=true := join_run_checks checkedThrough31 checked_run_part32

private theorem paidThrough32 : (∑ i∈Ico 115 511,runSpatial i)=67272215403 := @join_run_cost 115 499 511 62734649680 4537565723 (by decide) (by decide) paidThrough31 paid_run_part32

private theorem checkedThrough33 : checkRuns 115 408=true := join_run_checks checkedThrough32 checked_run_part33

private theorem paidThrough33 : (∑ i∈Ico 115 523,runSpatial i)=72816265745 := @join_run_cost 115 511 523 67272215403 5544050342 (by decide) (by decide) paidThrough32 paid_run_part33

private theorem checkedThrough34 : checkRuns 115 420=true := join_run_checks checkedThrough33 checked_run_part34

private theorem paidThrough34 : (∑ i∈Ico 115 535,runSpatial i)=80190243523 := @join_run_cost 115 523 535 72816265745 7373977778 (by decide) (by decide) paidThrough33 paid_run_part34

private theorem checkedThrough35 : checkRuns 115 428=true := join_run_checks checkedThrough34 checked_run_part35

private theorem paidThrough35 : (∑ i∈Ico 115 543,runSpatial i)=87064641671 := @join_run_cost 115 535 543 80190243523 6874398148 (by decide) (by decide) paidThrough34 paid_run_part35

theorem runSpatial_total : (∑ i∈Ico 115 543,runSpatial i)=87064641671 := paidThrough35

theorem runSpatial_sound {n A i : ℕ} (theta : Theta4) (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^4572≤(n^2+2*n)^4) (hi : i∈Ico 115 543) :
    |halfTentRectangle n A (upperModuli 462 (level i)) (primesInBit anchor i) sieveSign (weight anchor.mark)| ≤
      value (runSpatial i)*halfTableVolume n 462 := by
  have inside : i∈List.range' 115 428 := List.mem_range'_1.mpr (mem_Ico.mp hi)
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

end OppermannP2.D9Terminal.H1144
