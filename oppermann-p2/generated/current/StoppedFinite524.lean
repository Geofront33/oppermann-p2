import CoupledProductionPayments000
import CoupledProductionPayments001
import CoupledProductionPayments002
import CoupledProductionPayments003
import CoupledProductionPayments004
import CoupledProductionPayments005
import CoupledProductionPayments006
import CoupledProductionPayments007
import CoupledProductionPayments008
import CoupledProductionPayments009
import CoupledProductionPayments010
import CoupledProductionPayments011
import CoupledProductionPayments012
import CoupledProductionPayments013
import CoupledProductionPayments014
import CoupledProductionPayments015
import CoupledProductionPayments016
import CoupledProductionPayments017
import CoupledProductionPayments018
import CoupledProductionPayments019
import CoupledProductionPayments020
import CoupledProductionPayments021
import CoupledProductionPayments022
import CoupledProductionPayments023
import CoupledProductionPayments024
import CoupledProductionPayments025
import CoupledProductionPayments026
import CoupledProductionPayments027
import CoupledProductionPayments028
import CoupledProductionPayments029
import CoupledProductionPayments030
import CoupledProductionPayments031
import CoupledProductionPayments032
import CoupledProductionPayments033
import CoupledProductionPayments034
import CoupledProductionPayments035
import CoupledProductionPayments036
import CoupledProductionPayments037
import CoupledProductionPayments038
import CoupledProductionPayments039
import CoupledProductionPayments040
import CoupledProductionPayments041
import CoupledProductionPayments042
import CoupledProductionPayments043
import CoupledProductionPayments044
import CoupledProductionPayments045
import CoupledProductionPayments046
import CoupledProductionPayments047
import CoupledProductionPayments048
import CoupledProductionPayments049
import CoupledProductionPayments050
import CoupledProductionPayments051
import CoupledProductionPayments052
import CoupledProductionPayments053
import CoupledProductionPayments054
import CoupledProductionPayments055
import CoupledProductionPayments056
import CoupledProductionPayments057
import CoupledProductionPayments058
import CoupledProductionPayments059
import CoupledProductionPayments060
import CoupledProductionPayments061
import CoupledProductionPayments062
import CoupledProductionPayments063
import CoupledProductionPayments064
import CoupledProductionPayments065
import CoupledProductionPayments066
import CoupledProductionPayments067
import CoupledProductionPayments068
import CoupledProductionPayments069
import CoupledProductionPayments070
import CoupledProductionPayments071
import CoupledProductionPayments072
import CoupledProductionPayments073
import CoupledProductionPayments074
import CoupledProductionPayments075
import CoupledProductionPayments076
import CoupledProductionPayments077
import CoupledProductionPayments078
import CoupledProductionPayments079
import CoupledProductionPayments080
import CoupledProductionPayments081
import CoupledProductionPayments082
import CoupledProductionPayments083
import CoupledProductionPayments084
import CoupledProductionPayments085
import CoupledProductionPayments086
import CoupledProductionPayments087

namespace OppermannP2.CoupledLattice.Packed.StoppedFinite524

open HalfTerminalFive

theorem count4992To6400 {n : ℕ} (inside : InFiniteScore 4992 6400 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=5504) CoupledProductionPayments000.counts CoupledProductionPayments001.counts inside

theorem count7424To9472 {n : ℕ} (inside : InFiniteScore 7424 9472 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=8448) CoupledProductionPayments003.counts CoupledProductionPayments004.counts inside

theorem count6400To9472 {n : ℕ} (inside : InFiniteScore 6400 9472 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=7424) CoupledProductionPayments002.counts count7424To9472 inside

theorem count4992To9472 {n : ℕ} (inside : InFiniteScore 4992 9472 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=6400) count4992To6400 count6400To9472 inside

theorem count10496To12544 {n : ℕ} (inside : InFiniteScore 10496 12544 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=11520) CoupledProductionPayments006.counts CoupledProductionPayments007.counts inside

theorem count9472To12544 {n : ℕ} (inside : InFiniteScore 9472 12544 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=10496) CoupledProductionPayments005.counts count10496To12544 inside

theorem count13568To15616 {n : ℕ} (inside : InFiniteScore 13568 15616 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=14592) CoupledProductionPayments009.counts CoupledProductionPayments010.counts inside

theorem count12544To15616 {n : ℕ} (inside : InFiniteScore 12544 15616 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=13568) CoupledProductionPayments008.counts count13568To15616 inside

theorem count9472To15616 {n : ℕ} (inside : InFiniteScore 9472 15616 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=12544) count9472To12544 count12544To15616 inside

theorem count4992To15616 {n : ℕ} (inside : InFiniteScore 4992 15616 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=9472) count4992To9472 count9472To15616 inside

theorem count15616To17664 {n : ℕ} (inside : InFiniteScore 15616 17664 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=16640) CoupledProductionPayments011.counts CoupledProductionPayments012.counts inside

theorem count18688To20736 {n : ℕ} (inside : InFiniteScore 18688 20736 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=19712) CoupledProductionPayments014.counts CoupledProductionPayments015.counts inside

theorem count17664To20736 {n : ℕ} (inside : InFiniteScore 17664 20736 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=18688) CoupledProductionPayments013.counts count18688To20736 inside

theorem count15616To20736 {n : ℕ} (inside : InFiniteScore 15616 20736 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=17664) count15616To17664 count17664To20736 inside

theorem count21760To23296 {n : ℕ} (inside : InFiniteScore 21760 23296 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=22784) CoupledProductionPayments017.counts CoupledProductionPayments018.counts inside

theorem count20736To23296 {n : ℕ} (inside : InFiniteScore 20736 23296 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=21760) CoupledProductionPayments016.counts count21760To23296 inside

theorem count23808To24832 {n : ℕ} (inside : InFiniteScore 23808 24832 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=24320) CoupledProductionPayments020.counts CoupledProductionPayments021.counts inside

theorem count23296To24832 {n : ℕ} (inside : InFiniteScore 23296 24832 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=23808) CoupledProductionPayments019.counts count23808To24832 inside

theorem count20736To24832 {n : ℕ} (inside : InFiniteScore 20736 24832 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=23296) count20736To23296 count23296To24832 inside

theorem count15616To24832 {n : ℕ} (inside : InFiniteScore 15616 24832 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=20736) count15616To20736 count20736To24832 inside

theorem count4992To24832 {n : ℕ} (inside : InFiniteScore 4992 24832 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=15616) count4992To15616 count15616To24832 inside

theorem count24832To25856 {n : ℕ} (inside : InFiniteScore 24832 25856 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=25344) CoupledProductionPayments022.counts CoupledProductionPayments023.counts inside

theorem count26368To26976 {n : ℕ} (inside : InFiniteScore 26368 26976 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=26720) CoupledProductionPayments025.counts CoupledProductionPayments026.counts inside

theorem count25856To26976 {n : ℕ} (inside : InFiniteScore 25856 26976 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=26368) CoupledProductionPayments024.counts count26368To26976 inside

theorem count24832To26976 {n : ℕ} (inside : InFiniteScore 24832 26976 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=25856) count24832To25856 count25856To26976 inside

theorem count27232To27744 {n : ℕ} (inside : InFiniteScore 27232 27744 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=27488) CoupledProductionPayments028.counts CoupledProductionPayments029.counts inside

theorem count26976To27744 {n : ℕ} (inside : InFiniteScore 26976 27744 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=27232) CoupledProductionPayments027.counts count27232To27744 inside

theorem count28000To28416 {n : ℕ} (inside : InFiniteScore 28000 28416 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=28256) CoupledProductionPayments031.counts CoupledProductionPayments032.counts inside

theorem count27744To28416 {n : ℕ} (inside : InFiniteScore 27744 28416 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=28000) CoupledProductionPayments030.counts count28000To28416 inside

theorem count26976To28416 {n : ℕ} (inside : InFiniteScore 26976 28416 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=27744) count26976To27744 count27744To28416 inside

theorem count24832To28416 {n : ℕ} (inside : InFiniteScore 24832 28416 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=26976) count24832To26976 count26976To28416 inside

theorem count28416To28672 {n : ℕ} (inside : InFiniteScore 28416 28672 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=28544) CoupledProductionPayments033.counts CoupledProductionPayments034.counts inside

theorem count28800To29056 {n : ℕ} (inside : InFiniteScore 28800 29056 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=28928) CoupledProductionPayments036.counts CoupledProductionPayments037.counts inside

theorem count28672To29056 {n : ℕ} (inside : InFiniteScore 28672 29056 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=28800) CoupledProductionPayments035.counts count28800To29056 inside

theorem count28416To29056 {n : ℕ} (inside : InFiniteScore 28416 29056 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=28672) count28416To28672 count28672To29056 inside

theorem count29184To29440 {n : ℕ} (inside : InFiniteScore 29184 29440 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=29312) CoupledProductionPayments039.counts CoupledProductionPayments040.counts inside

theorem count29056To29440 {n : ℕ} (inside : InFiniteScore 29056 29440 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=29184) CoupledProductionPayments038.counts count29184To29440 inside

theorem count29568To29824 {n : ℕ} (inside : InFiniteScore 29568 29824 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=29696) CoupledProductionPayments042.counts CoupledProductionPayments043.counts inside

theorem count29440To29824 {n : ℕ} (inside : InFiniteScore 29440 29824 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=29568) CoupledProductionPayments041.counts count29568To29824 inside

theorem count29056To29824 {n : ℕ} (inside : InFiniteScore 29056 29824 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=29440) count29056To29440 count29440To29824 inside

theorem count28416To29824 {n : ℕ} (inside : InFiniteScore 28416 29824 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=29056) count28416To29056 count29056To29824 inside

theorem count24832To29824 {n : ℕ} (inside : InFiniteScore 24832 29824 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=28416) count24832To28416 count28416To29824 inside

theorem count4992To29824 {n : ℕ} (inside : InFiniteScore 4992 29824 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=24832) count4992To24832 count24832To29824 inside

theorem count29824To30080 {n : ℕ} (inside : InFiniteScore 29824 30080 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=29952) CoupledProductionPayments044.counts CoupledProductionPayments045.counts inside

theorem count30208To30464 {n : ℕ} (inside : InFiniteScore 30208 30464 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=30336) CoupledProductionPayments047.counts CoupledProductionPayments048.counts inside

theorem count30080To30464 {n : ℕ} (inside : InFiniteScore 30080 30464 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=30208) CoupledProductionPayments046.counts count30208To30464 inside

theorem count29824To30464 {n : ℕ} (inside : InFiniteScore 29824 30464 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=30080) count29824To30080 count30080To30464 inside

theorem count30592To30720 {n : ℕ} (inside : InFiniteScore 30592 30720 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=30656) CoupledProductionPayments050.counts CoupledProductionPayments051.counts inside

theorem count30464To30720 {n : ℕ} (inside : InFiniteScore 30464 30720 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=30592) CoupledProductionPayments049.counts count30592To30720 inside

theorem count30784To30912 {n : ℕ} (inside : InFiniteScore 30784 30912 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=30848) CoupledProductionPayments053.counts CoupledProductionPayments054.counts inside

theorem count30720To30912 {n : ℕ} (inside : InFiniteScore 30720 30912 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=30784) CoupledProductionPayments052.counts count30784To30912 inside

theorem count30464To30912 {n : ℕ} (inside : InFiniteScore 30464 30912 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=30720) count30464To30720 count30720To30912 inside

theorem count29824To30912 {n : ℕ} (inside : InFiniteScore 29824 30912 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=30464) count29824To30464 count30464To30912 inside

theorem count30912To30976 {n : ℕ} (inside : InFiniteScore 30912 30976 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=30944) CoupledProductionPayments055.counts CoupledProductionPayments056.counts inside

theorem count31008To31072 {n : ℕ} (inside : InFiniteScore 31008 31072 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=31040) CoupledProductionPayments058.counts CoupledProductionPayments059.counts inside

theorem count30976To31072 {n : ℕ} (inside : InFiniteScore 30976 31072 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=31008) CoupledProductionPayments057.counts count31008To31072 inside

theorem count30912To31072 {n : ℕ} (inside : InFiniteScore 30912 31072 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=30976) count30912To30976 count30976To31072 inside

theorem count31104To31168 {n : ℕ} (inside : InFiniteScore 31104 31168 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=31136) CoupledProductionPayments061.counts CoupledProductionPayments062.counts inside

theorem count31072To31168 {n : ℕ} (inside : InFiniteScore 31072 31168 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=31104) CoupledProductionPayments060.counts count31104To31168 inside

theorem count31176To31192 {n : ℕ} (inside : InFiniteScore 31176 31192 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=31184) CoupledProductionPayments064.counts CoupledProductionPayments065.counts inside

theorem count31168To31192 {n : ℕ} (inside : InFiniteScore 31168 31192 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=31176) CoupledProductionPayments063.counts count31176To31192 inside

theorem count31072To31192 {n : ℕ} (inside : InFiniteScore 31072 31192 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=31168) count31072To31168 count31168To31192 inside

theorem count30912To31192 {n : ℕ} (inside : InFiniteScore 30912 31192 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=31072) count30912To31072 count31072To31192 inside

theorem count29824To31192 {n : ℕ} (inside : InFiniteScore 29824 31192 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=30912) count29824To30912 count30912To31192 inside

theorem count31192To31208 {n : ℕ} (inside : InFiniteScore 31192 31208 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=31200) CoupledProductionPayments066.counts CoupledProductionPayments067.counts inside

theorem count31216To31232 {n : ℕ} (inside : InFiniteScore 31216 31232 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=31224) CoupledProductionPayments069.counts CoupledProductionPayments070.counts inside

theorem count31208To31232 {n : ℕ} (inside : InFiniteScore 31208 31232 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=31216) CoupledProductionPayments068.counts count31216To31232 inside

theorem count31192To31232 {n : ℕ} (inside : InFiniteScore 31192 31232 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=31208) count31192To31208 count31208To31232 inside

theorem count31240To31256 {n : ℕ} (inside : InFiniteScore 31240 31256 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=31248) CoupledProductionPayments072.counts CoupledProductionPayments073.counts inside

theorem count31232To31256 {n : ℕ} (inside : InFiniteScore 31232 31256 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=31240) CoupledProductionPayments071.counts count31240To31256 inside

theorem count31264To31280 {n : ℕ} (inside : InFiniteScore 31264 31280 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=31272) CoupledProductionPayments075.counts CoupledProductionPayments076.counts inside

theorem count31256To31280 {n : ℕ} (inside : InFiniteScore 31256 31280 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=31264) CoupledProductionPayments074.counts count31264To31280 inside

theorem count31232To31280 {n : ℕ} (inside : InFiniteScore 31232 31280 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=31256) count31232To31256 count31256To31280 inside

theorem count31192To31280 {n : ℕ} (inside : InFiniteScore 31192 31280 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=31232) count31192To31232 count31232To31280 inside

theorem count31280To31296 {n : ℕ} (inside : InFiniteScore 31280 31296 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=31288) CoupledProductionPayments077.counts CoupledProductionPayments078.counts inside

theorem count31552To32064 {n : ℕ} (inside : InFiniteScore 31552 32064 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=31808) CoupledProductionPayments080.counts CoupledProductionPayments081.counts inside

theorem count31296To32064 {n : ℕ} (inside : InFiniteScore 31296 32064 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=31552) CoupledProductionPayments079.counts count31552To32064 inside

theorem count31280To32064 {n : ℕ} (inside : InFiniteScore 31280 32064 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=31296) count31280To31296 count31296To32064 inside

theorem count32320To32832 {n : ℕ} (inside : InFiniteScore 32320 32832 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=32576) CoupledProductionPayments083.counts CoupledProductionPayments084.counts inside

theorem count32064To32832 {n : ℕ} (inside : InFiniteScore 32064 32832 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=32320) CoupledProductionPayments082.counts count32320To32832 inside

theorem count33088To33536 {n : ℕ} (inside : InFiniteScore 33088 33536 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=33344) CoupledProductionPayments086.counts CoupledProductionPayments087.counts inside

theorem count32832To33536 {n : ℕ} (inside : InFiniteScore 32832 33536 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=33088) CoupledProductionPayments085.counts count33088To33536 inside

theorem count32064To33536 {n : ℕ} (inside : InFiniteScore 32064 33536 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=32832) count32064To32832 count32832To33536 inside

theorem count31280To33536 {n : ℕ} (inside : InFiniteScore 31280 33536 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=32064) count31280To32064 count32064To33536 inside

theorem count31192To33536 {n : ℕ} (inside : InFiniteScore 31192 33536 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=31280) count31192To31280 count31280To33536 inside

theorem count29824To33536 {n : ℕ} (inside : InFiniteScore 29824 33536 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=31192) count29824To31192 count31192To33536 inside

theorem count4992To33536 {n : ℕ} (inside : InFiniteScore 4992 33536 n) :
    TentCountAt 3421467 n :=
  tentCountAcross (mid:=29824) count4992To29824 count29824To33536 inside

theorem counts {n : ℕ} : InFiniteScore 4992 33536 n → TentCountAt 3421467 n :=
  count4992To33536

#print axioms counts

end OppermannP2.CoupledLattice.Packed.StoppedFinite524
