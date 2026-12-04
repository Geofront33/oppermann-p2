module

public import LegendreP2.JointSegment04
public import LegendreP2.JointSegmentBatch0
public import LegendreP2.JointSegmentBatch1
public import LegendreP2.JointSegmentBatch2
public import LegendreP2.JointSegmentBatch3
public import LegendreP2.JointSegmentBatch4
public import LegendreP2.JointSegmentBatch5
public import LegendreP2.JointSegmentBatch6
public import LegendreP2.JointSegmentBatch7

@[expose] public section

namespace LegendreP2.Joint.PrimeSegments

/-- Verified prime bits for each of the 60 new consecutive intervals of length 2²⁰. -/
noncomputable def bitsAt : ℕ→ℕ
  | 4=>S4.bits
  | 5=>S5.bits
  | 6=>S6.bits
  | 7=>S7.bits
  | 8=>S8.bits
  | 9=>S9.bits
  | 10=>S10.bits
  | 11=>S11.bits
  | 12=>S12.bits
  | 13=>S13.bits
  | 14=>S14.bits
  | 15=>S15.bits
  | 16=>S16.bits
  | 17=>S17.bits
  | 18=>S18.bits
  | 19=>S19.bits
  | 20=>S20.bits
  | 21=>S21.bits
  | 22=>S22.bits
  | 23=>S23.bits
  | 24=>S24.bits
  | 25=>S25.bits
  | 26=>S26.bits
  | 27=>S27.bits
  | 28=>S28.bits
  | 29=>S29.bits
  | 30=>S30.bits
  | 31=>S31.bits
  | 32=>S32.bits
  | 33=>S33.bits
  | 34=>S34.bits
  | 35=>S35.bits
  | 36=>S36.bits
  | 37=>S37.bits
  | 38=>S38.bits
  | 39=>S39.bits
  | 40=>S40.bits
  | 41=>S41.bits
  | 42=>S42.bits
  | 43=>S43.bits
  | 44=>S44.bits
  | 45=>S45.bits
  | 46=>S46.bits
  | 47=>S47.bits
  | 48=>S48.bits
  | 49=>S49.bits
  | 50=>S50.bits
  | 51=>S51.bits
  | 52=>S52.bits
  | 53=>S53.bits
  | 54=>S54.bits
  | 55=>S55.bits
  | 56=>S56.bits
  | 57=>S57.bits
  | 58=>S58.bits
  | 59=>S59.bits
  | 60=>S60.bits
  | 61=>S61.bits
  | 62=>S62.bits
  | 63=>S63.bits
  | _=>0

theorem all_bits : ∀ i, 4 ≤ i → i < 64 → atBlock i=bitsAt i
  | 0,h,_=>by omega
  | 1,h,_=>by omega
  | 2,h,_=>by omega
  | 3,h,_=>by omega
  | 4,_,_=>S4.verified
  | 5,_,_=>S5.verified
  | 6,_,_=>S6.verified
  | 7,_,_=>S7.verified
  | 8,_,_=>S8.verified
  | 9,_,_=>S9.verified
  | 10,_,_=>S10.verified
  | 11,_,_=>S11.verified
  | 12,_,_=>S12.verified
  | 13,_,_=>S13.verified
  | 14,_,_=>S14.verified
  | 15,_,_=>S15.verified
  | 16,_,_=>S16.verified
  | 17,_,_=>S17.verified
  | 18,_,_=>S18.verified
  | 19,_,_=>S19.verified
  | 20,_,_=>S20.verified
  | 21,_,_=>S21.verified
  | 22,_,_=>S22.verified
  | 23,_,_=>S23.verified
  | 24,_,_=>S24.verified
  | 25,_,_=>S25.verified
  | 26,_,_=>S26.verified
  | 27,_,_=>S27.verified
  | 28,_,_=>S28.verified
  | 29,_,_=>S29.verified
  | 30,_,_=>S30.verified
  | 31,_,_=>S31.verified
  | 32,_,_=>S32.verified
  | 33,_,_=>S33.verified
  | 34,_,_=>S34.verified
  | 35,_,_=>S35.verified
  | 36,_,_=>S36.verified
  | 37,_,_=>S37.verified
  | 38,_,_=>S38.verified
  | 39,_,_=>S39.verified
  | 40,_,_=>S40.verified
  | 41,_,_=>S41.verified
  | 42,_,_=>S42.verified
  | 43,_,_=>S43.verified
  | 44,_,_=>S44.verified
  | 45,_,_=>S45.verified
  | 46,_,_=>S46.verified
  | 47,_,_=>S47.verified
  | 48,_,_=>S48.verified
  | 49,_,_=>S49.verified
  | 50,_,_=>S50.verified
  | 51,_,_=>S51.verified
  | 52,_,_=>S52.verified
  | 53,_,_=>S53.verified
  | 54,_,_=>S54.verified
  | 55,_,_=>S55.verified
  | 56,_,_=>S56.verified
  | 57,_,_=>S57.verified
  | 58,_,_=>S58.verified
  | 59,_,_=>S59.verified
  | 60,_,_=>S60.verified
  | 61,_,_=>S61.verified
  | 62,_,_=>S62.verified
  | 63,_,_=>S63.verified
  | n+64,_,h=>by omega

end LegendreP2.Joint.PrimeSegments
