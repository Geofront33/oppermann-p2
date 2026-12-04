import OppermannP2.InitialCertificate.FrontierProducts

namespace OppermannP2.InitialCertificate

open LegendreP2.FiniteCheck

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 9000000

theorem frontierWindow1 : PrimeWindow 111669150944 111748120288 416 :=
  frontierWindow% 19 (include_str ".."/".."/"initial-data"/"frontier-1.cert")

theorem frontierWindow2 : PrimeWindow 223338300640 223417242070 416 :=
  frontierWindow% 19 (include_str ".."/".."/"initial-data"/"frontier-2.cert")

theorem frontierWindow3 : PrimeWindow 446676600032 446779072688 416 :=
  frontierWindow% 20 (include_str ".."/".."/"initial-data"/"frontier-3.cert")

theorem frontierWindow4 : PrimeWindow 893353198816 893459814035 416 :=
  frontierWindow% 20 (include_str ".."/".."/"initial-data"/"frontier-4.cert")

theorem frontierWindow5 : PrimeWindow 1786706396384 1786813005241 416 :=
  frontierWindow% 21 (include_str ".."/".."/"initial-data"/"frontier-5.cert")

theorem frontierWindow6 : PrimeWindow 3573412791520 3573537396185 416 :=
  frontierWindow% 21 (include_str ".."/".."/"initial-data"/"frontier-6.cert")

theorem frontierWindow7 : PrimeWindow 8796093023744 8796313230217 512 :=
  frontierWindow% 22 (include_str ".."/".."/"initial-data"/"frontier-7.cert")

theorem frontierWindow8 : PrimeWindow 16492674418080 16492877172573 480 :=
  frontierWindow% 22 (include_str ".."/".."/"initial-data"/"frontier-8.cert")

end OppermannP2.InitialCertificate
