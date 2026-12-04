import OppermannP2.Analytic.D9RunTable1119P0

import OppermannP2.Analytic.D9RunTable1119P1

import OppermannP2.Analytic.D9RunTable1119P2

import OppermannP2.Analytic.D9RunTable1119P3

import OppermannP2.Analytic.D9RunTable1119P4

import OppermannP2.Analytic.D9RunTable1119P5

import OppermannP2.Analytic.D9RunTable1119P6

import OppermannP2.Analytic.D9RunTable1119P7

import OppermannP2.Analytic.D9RunTable1119P8

import OppermannP2.Analytic.D9RunTable1119P9

import OppermannP2.Analytic.D9RunTable1119P10

import OppermannP2.Analytic.D9RunTable1119P11

import OppermannP2.Analytic.D9RunTable1119P12

import OppermannP2.Analytic.D9RunTable1119P13

import OppermannP2.Analytic.D9RunTable1119P14

import OppermannP2.Analytic.D9RunTable1119P15

import OppermannP2.Analytic.D9RunTable1119P16

import OppermannP2.Analytic.D9RunTable1119P17

import OppermannP2.Analytic.D9RunTable1119P18

import OppermannP2.Analytic.D9RunTable1119P19

import OppermannP2.Analytic.D9RunTable1119P20

import OppermannP2.Analytic.D9RunTable1119P21

import OppermannP2.Analytic.D9RunTable1119P22

import OppermannP2.Analytic.D9RunTable1119P23

import OppermannP2.Analytic.D9RunTable1119P24

import OppermannP2.Analytic.D9RunTable1119P25

import OppermannP2.Analytic.D9RunTable1119P26

import OppermannP2.Analytic.D9RunTable1119P27

import OppermannP2.Analytic.D9RunTable1119P28

import OppermannP2.Analytic.D9RunTable1119P29

import OppermannP2.Analytic.D9RunTable1119P30

import OppermannP2.Analytic.D9RunTable1119P31

import OppermannP2.Analytic.D9RunTable1119P32

import OppermannP2.Analytic.D9RunTable1119P33

import OppermannP2.Analytic.D9RunTable1119P34

namespace OppermannP2.D9Terminal.H1119

open Finset Real BrunBudget D9CoarseProfile

open BrunMarkedAdapter (sieveSign)

open HighMarkedRosser (upperModuli weight)

open HalfTable (halfTableVolume)

open LegendreP2.DyadicPrimeMass (Theta4)

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem checkedThrough0 : checkRuns 113 12=true := checked_run_part0

private theorem paidThrough0 : (∑ i∈Ico 113 125,runSpatial i)=410506115 := paid_run_part0

private theorem checkedThrough1 : checkRuns 113 24=true := join_run_checks checkedThrough0 checked_run_part1

private theorem paidThrough1 : (∑ i∈Ico 113 137,runSpatial i)=811474376 := @join_run_cost 113 125 137 410506115 400968261 (by decide) (by decide) paidThrough0 paid_run_part1

private theorem checkedThrough2 : checkRuns 113 36=true := join_run_checks checkedThrough1 checked_run_part2

private theorem paidThrough2 : (∑ i∈Ico 113 149,runSpatial i)=1204361529 := @join_run_cost 113 137 149 811474376 392887153 (by decide) (by decide) paidThrough1 paid_run_part2

private theorem checkedThrough3 : checkRuns 113 48=true := join_run_checks checkedThrough2 checked_run_part3

private theorem paidThrough3 : (∑ i∈Ico 113 161,runSpatial i)=1694836026 := @join_run_cost 113 149 161 1204361529 490474497 (by decide) (by decide) paidThrough2 paid_run_part3

private theorem checkedThrough4 : checkRuns 113 60=true := join_run_checks checkedThrough3 checked_run_part4

private theorem paidThrough4 : (∑ i∈Ico 113 173,runSpatial i)=2225334767 := @join_run_cost 113 161 173 1694836026 530498741 (by decide) (by decide) paidThrough3 paid_run_part4

private theorem checkedThrough5 : checkRuns 113 72=true := join_run_checks checkedThrough4 checked_run_part5

private theorem paidThrough5 : (∑ i∈Ico 113 185,runSpatial i)=3010393022 := @join_run_cost 113 173 185 2225334767 785058255 (by decide) (by decide) paidThrough4 paid_run_part5

private theorem checkedThrough6 : checkRuns 113 84=true := join_run_checks checkedThrough5 checked_run_part6

private theorem paidThrough6 : (∑ i∈Ico 113 197,runSpatial i)=4003783114 := @join_run_cost 113 185 197 3010393022 993390092 (by decide) (by decide) paidThrough5 paid_run_part6

private theorem checkedThrough7 : checkRuns 113 96=true := join_run_checks checkedThrough6 checked_run_part7

private theorem paidThrough7 : (∑ i∈Ico 113 209,runSpatial i)=5206713310 := @join_run_cost 113 197 209 4003783114 1202930196 (by decide) (by decide) paidThrough6 paid_run_part7

private theorem checkedThrough8 : checkRuns 113 108=true := join_run_checks checkedThrough7 checked_run_part8

private theorem paidThrough8 : (∑ i∈Ico 113 221,runSpatial i)=6616591369 := @join_run_cost 113 209 221 5206713310 1409878059 (by decide) (by decide) paidThrough7 paid_run_part8

private theorem checkedThrough9 : checkRuns 113 120=true := join_run_checks checkedThrough8 checked_run_part9

private theorem paidThrough9 : (∑ i∈Ico 113 233,runSpatial i)=8266728045 := @join_run_cost 113 221 233 6616591369 1650136676 (by decide) (by decide) paidThrough8 paid_run_part9

private theorem checkedThrough10 : checkRuns 113 132=true := join_run_checks checkedThrough9 checked_run_part10

private theorem paidThrough10 : (∑ i∈Ico 113 245,runSpatial i)=10289897350 := @join_run_cost 113 233 245 8266728045 2023169305 (by decide) (by decide) paidThrough9 paid_run_part10

private theorem checkedThrough11 : checkRuns 113 144=true := join_run_checks checkedThrough10 checked_run_part11

private theorem paidThrough11 : (∑ i∈Ico 113 257,runSpatial i)=12684447771 := @join_run_cost 113 245 257 10289897350 2394550421 (by decide) (by decide) paidThrough10 paid_run_part11

private theorem checkedThrough12 : checkRuns 113 156=true := join_run_checks checkedThrough11 checked_run_part12

private theorem paidThrough12 : (∑ i∈Ico 113 269,runSpatial i)=15530709712 := @join_run_cost 113 257 269 12684447771 2846261941 (by decide) (by decide) paidThrough11 paid_run_part12

private theorem checkedThrough13 : checkRuns 113 168=true := join_run_checks checkedThrough12 checked_run_part13

private theorem paidThrough13 : (∑ i∈Ico 113 281,runSpatial i)=18881975714 := @join_run_cost 113 269 281 15530709712 3351266002 (by decide) (by decide) paidThrough12 paid_run_part13

private theorem checkedThrough14 : checkRuns 113 180=true := join_run_checks checkedThrough13 checked_run_part14

private theorem paidThrough14 : (∑ i∈Ico 113 293,runSpatial i)=22211416243 := @join_run_cost 113 281 293 18881975714 3329440529 (by decide) (by decide) paidThrough13 paid_run_part14

private theorem checkedThrough15 : checkRuns 113 192=true := join_run_checks checkedThrough14 checked_run_part15

private theorem paidThrough15 : (∑ i∈Ico 113 305,runSpatial i)=25626932247 := @join_run_cost 113 293 305 22211416243 3415516004 (by decide) (by decide) paidThrough14 paid_run_part15

private theorem checkedThrough16 : checkRuns 113 204=true := join_run_checks checkedThrough15 checked_run_part16

private theorem paidThrough16 : (∑ i∈Ico 113 317,runSpatial i)=28330608629 := @join_run_cost 113 305 317 25626932247 2703676382 (by decide) (by decide) paidThrough15 paid_run_part16

private theorem checkedThrough17 : checkRuns 113 216=true := join_run_checks checkedThrough16 checked_run_part17

private theorem paidThrough17 : (∑ i∈Ico 113 329,runSpatial i)=31104634974 := @join_run_cost 113 317 329 28330608629 2774026345 (by decide) (by decide) paidThrough16 paid_run_part17

private theorem checkedThrough18 : checkRuns 113 228=true := join_run_checks checkedThrough17 checked_run_part18

private theorem paidThrough18 : (∑ i∈Ico 113 341,runSpatial i)=33662052684 := @join_run_cost 113 329 341 31104634974 2557417710 (by decide) (by decide) paidThrough17 paid_run_part18

private theorem checkedThrough19 : checkRuns 113 240=true := join_run_checks checkedThrough18 checked_run_part19

private theorem paidThrough19 : (∑ i∈Ico 113 353,runSpatial i)=36140634031 := @join_run_cost 113 341 353 33662052684 2478581347 (by decide) (by decide) paidThrough18 paid_run_part19

private theorem checkedThrough20 : checkRuns 113 252=true := join_run_checks checkedThrough19 checked_run_part20

private theorem paidThrough20 : (∑ i∈Ico 113 365,runSpatial i)=38541699111 := @join_run_cost 113 353 365 36140634031 2401065080 (by decide) (by decide) paidThrough19 paid_run_part20

private theorem checkedThrough21 : checkRuns 113 264=true := join_run_checks checkedThrough20 checked_run_part21

private theorem paidThrough21 : (∑ i∈Ico 113 377,runSpatial i)=40971486805 := @join_run_cost 113 365 377 38541699111 2429787694 (by decide) (by decide) paidThrough20 paid_run_part21

private theorem checkedThrough22 : checkRuns 113 276=true := join_run_checks checkedThrough21 checked_run_part22

private theorem paidThrough22 : (∑ i∈Ico 113 389,runSpatial i)=43421400259 := @join_run_cost 113 377 389 40971486805 2449913454 (by decide) (by decide) paidThrough21 paid_run_part22

private theorem checkedThrough23 : checkRuns 113 288=true := join_run_checks checkedThrough22 checked_run_part23

private theorem paidThrough23 : (∑ i∈Ico 113 401,runSpatial i)=45673273684 := @join_run_cost 113 389 401 43421400259 2251873425 (by decide) (by decide) paidThrough22 paid_run_part23

private theorem checkedThrough24 : checkRuns 113 300=true := join_run_checks checkedThrough23 checked_run_part24

private theorem paidThrough24 : (∑ i∈Ico 113 413,runSpatial i)=48031106683 := @join_run_cost 113 401 413 45673273684 2357832999 (by decide) (by decide) paidThrough23 paid_run_part24

private theorem checkedThrough25 : checkRuns 113 312=true := join_run_checks checkedThrough24 checked_run_part25

private theorem paidThrough25 : (∑ i∈Ico 113 425,runSpatial i)=50082564273 := @join_run_cost 113 413 425 48031106683 2051457590 (by decide) (by decide) paidThrough24 paid_run_part25

private theorem checkedThrough26 : checkRuns 113 324=true := join_run_checks checkedThrough25 checked_run_part26

private theorem paidThrough26 : (∑ i∈Ico 113 437,runSpatial i)=52221381236 := @join_run_cost 113 425 437 50082564273 2138816963 (by decide) (by decide) paidThrough25 paid_run_part26

private theorem checkedThrough27 : checkRuns 113 336=true := join_run_checks checkedThrough26 checked_run_part27

private theorem paidThrough27 : (∑ i∈Ico 113 449,runSpatial i)=54184923785 := @join_run_cost 113 437 449 52221381236 1963542549 (by decide) (by decide) paidThrough26 paid_run_part27

private theorem checkedThrough28 : checkRuns 113 348=true := join_run_checks checkedThrough27 checked_run_part28

private theorem paidThrough28 : (∑ i∈Ico 113 461,runSpatial i)=56691626809 := @join_run_cost 113 449 461 54184923785 2506703024 (by decide) (by decide) paidThrough27 paid_run_part28

private theorem checkedThrough29 : checkRuns 113 360=true := join_run_checks checkedThrough28 checked_run_part29

private theorem paidThrough29 : (∑ i∈Ico 113 473,runSpatial i)=59854585716 := @join_run_cost 113 461 473 56691626809 3162958907 (by decide) (by decide) paidThrough28 paid_run_part29

private theorem checkedThrough30 : checkRuns 113 372=true := join_run_checks checkedThrough29 checked_run_part30

private theorem paidThrough30 : (∑ i∈Ico 113 485,runSpatial i)=63422430278 := @join_run_cost 113 473 485 59854585716 3567844562 (by decide) (by decide) paidThrough29 paid_run_part30

private theorem checkedThrough31 : checkRuns 113 384=true := join_run_checks checkedThrough30 checked_run_part31

private theorem paidThrough31 : (∑ i∈Ico 113 497,runSpatial i)=67916261713 := @join_run_cost 113 485 497 63422430278 4493831435 (by decide) (by decide) paidThrough30 paid_run_part31

private theorem checkedThrough32 : checkRuns 113 396=true := join_run_checks checkedThrough31 checked_run_part32

private theorem paidThrough32 : (∑ i∈Ico 113 509,runSpatial i)=73245735310 := @join_run_cost 113 497 509 67916261713 5329473597 (by decide) (by decide) paidThrough31 paid_run_part32

private theorem checkedThrough33 : checkRuns 113 408=true := join_run_checks checkedThrough32 checked_run_part33

private theorem paidThrough33 : (∑ i∈Ico 113 521,runSpatial i)=80291727011 := @join_run_cost 113 509 521 73245735310 7045991701 (by decide) (by decide) paidThrough32 paid_run_part33

private theorem checkedThrough34 : checkRuns 113 418=true := join_run_checks checkedThrough33 checked_run_part34

private theorem paidThrough34 : (∑ i∈Ico 113 531,runSpatial i)=88726853377 := @join_run_cost 113 521 531 80291727011 8435126366 (by decide) (by decide) paidThrough33 paid_run_part34

theorem runSpatial_total : (∑ i∈Ico 113 531,runSpatial i)=88726853377 := paidThrough34

theorem runSpatial_sound {n A i : ℕ} (theta : Theta4) (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^4476≤(n^2+2*n)^4) (hi : i∈Ico 113 531) :
    |halfTentRectangle n A (upperModuli 452 (level i)) (primesInBit anchor i) sieveSign (weight anchor.mark)| ≤
      value (runSpatial i)*halfTableVolume n 452 := by
  have inside : i∈List.range' 113 418 := List.mem_range'_1.mpr (mem_Ico.mp hi)
  have checked_i : runChecked i := of_decide_eq_true (List.all_eq_true.mp checkedThrough34 i inside)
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

end OppermannP2.D9Terminal.H1119
