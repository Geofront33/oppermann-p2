import OppermannP2.HalfGreavesTwentyRows
import OppermannP2.HalfGreavesFamily9600Row21
import OppermannP2.HalfGreavesFamily9600Row22
import OppermannP2.HalfGreavesFamily9600Row23
import OppermannP2.HalfGreavesFamily9600Row24
import OppermannP2.HalfGreavesFamily9600Row25
import OppermannP2.HalfGreavesFamily9600Row26
import OppermannP2.HalfGreavesFamily9600Row27
import OppermannP2.HalfGreavesFamily9600Row28
import OppermannP2.HalfGreavesFamily9600Row29
import OppermannP2.HalfGreavesFamily9600Row30
import OppermannP2.HalfGreavesFamily9600Row31
import OppermannP2.HalfGreavesFamily9600Row32
import OppermannP2.HalfGreavesFamily9600Row33
import OppermannP2.HalfGreavesFamily9600Row34
import OppermannP2.HalfGreavesFamily9600Row35
import OppermannP2.HalfGreavesFamily9600Row36

namespace OppermannP2.HalfGreaves

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open CachedProfile.Family9600 (row21 row22 row23 row24 row25 row26 row27 row28 row29 row30 row31 row32 row33 row34 row35 row36)

/-- Both open-half witnesses on the union of the first thirty-six Greaves rows. -/
theorem thirty_six_rows (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^55-1 ≤ n) (upper : n ≤ 2^91-1) : HoldsAt n := by
  by_cases earlier : n ≤ 2^75-1
  · exact twenty_rows theta root lower earlier
  by_cases through21 : n ≤ 2^76-1
  · exact row21 theta root (by omega) through21
  by_cases through22 : n ≤ 2^77-1
  · exact row22 theta root (by omega) through22
  by_cases through23 : n ≤ 2^78-1
  · exact row23 theta root (by omega) through23
  by_cases through24 : n ≤ 2^79-1
  · exact row24 theta root (by omega) through24
  by_cases through25 : n ≤ 2^80-1
  · exact row25 theta root (by omega) through25
  by_cases through26 : n ≤ 2^81-1
  · exact row26 theta root (by omega) through26
  by_cases through27 : n ≤ 2^82-1
  · exact row27 theta root (by omega) through27
  by_cases through28 : n ≤ 2^83-1
  · exact row28 theta root (by omega) through28
  by_cases through29 : n ≤ 2^84-1
  · exact row29 theta root (by omega) through29
  by_cases through30 : n ≤ 2^85-1
  · exact row30 theta root (by omega) through30
  by_cases through31 : n ≤ 2^86-1
  · exact row31 theta root (by omega) through31
  by_cases through32 : n ≤ 2^87-1
  · exact row32 theta root (by omega) through32
  by_cases through33 : n ≤ 2^88-1
  · exact row33 theta root (by omega) through33
  by_cases through34 : n ≤ 2^89-1
  · exact row34 theta root (by omega) through34
  by_cases through35 : n ≤ 2^90-1
  · exact row35 theta root (by omega) through35
  · exact row36 theta root (by omega) upper

end OppermannP2.HalfGreaves
