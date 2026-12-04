module

public import LegendreP2.JointBankGroup0
public import LegendreP2.JointBankGroupBatch0
public import LegendreP2.JointBankGroupBatch1
public import LegendreP2.JointBankGroupBatch2
public import LegendreP2.JointBankGroupBatch3
public import LegendreP2.JointBankGroupBatch4
public import LegendreP2.JointBankGroupBatch5
public import LegendreP2.JointBankGroupBatch6
public import LegendreP2.JointBankGroupBatch7

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.Joint.PrimeSegments

set_option maxRecDepth 20000
set_option maxHeartbeats 0

open Lean Meta Elab Term in
elab "jointRecordedTotals%" : term => do
  let mut values := #[]
  for i in [:128] do
    let nm:=((`LegendreP2.Joint.PrimeSegments)++Name.mkSimple s!"G{i}")++`data
    let v←withTransparency .all (whnf (mkConst nm))
    values:=values.push v
  mkAppM ``List.toArray #[←mkListLit (mkConst ``Total) values.toList]

def data : Array Total := jointRecordedTotals%

def recorded (i : ℕ) := data[i]?.getD ⟨0,0,0⟩

theorem records : ∀ i, i < 128 → total (cut i) (cut (i+1))=recorded i
  | 0,_=>G0.checked
  | 1,_=>G1.checked
  | 2,_=>G2.checked
  | 3,_=>G3.checked
  | 4,_=>G4.checked
  | 5,_=>G5.checked
  | 6,_=>G6.checked
  | 7,_=>G7.checked
  | 8,_=>G8.checked
  | 9,_=>G9.checked
  | 10,_=>G10.checked
  | 11,_=>G11.checked
  | 12,_=>G12.checked
  | 13,_=>G13.checked
  | 14,_=>G14.checked
  | 15,_=>G15.checked
  | 16,_=>G16.checked
  | 17,_=>G17.checked
  | 18,_=>G18.checked
  | 19,_=>G19.checked
  | 20,_=>G20.checked
  | 21,_=>G21.checked
  | 22,_=>G22.checked
  | 23,_=>G23.checked
  | 24,_=>G24.checked
  | 25,_=>G25.checked
  | 26,_=>G26.checked
  | 27,_=>G27.checked
  | 28,_=>G28.checked
  | 29,_=>G29.checked
  | 30,_=>G30.checked
  | 31,_=>G31.checked
  | 32,_=>G32.checked
  | 33,_=>G33.checked
  | 34,_=>G34.checked
  | 35,_=>G35.checked
  | 36,_=>G36.checked
  | 37,_=>G37.checked
  | 38,_=>G38.checked
  | 39,_=>G39.checked
  | 40,_=>G40.checked
  | 41,_=>G41.checked
  | 42,_=>G42.checked
  | 43,_=>G43.checked
  | 44,_=>G44.checked
  | 45,_=>G45.checked
  | 46,_=>G46.checked
  | 47,_=>G47.checked
  | 48,_=>G48.checked
  | 49,_=>G49.checked
  | 50,_=>G50.checked
  | 51,_=>G51.checked
  | 52,_=>G52.checked
  | 53,_=>G53.checked
  | 54,_=>G54.checked
  | 55,_=>G55.checked
  | 56,_=>G56.checked
  | 57,_=>G57.checked
  | 58,_=>G58.checked
  | 59,_=>G59.checked
  | 60,_=>G60.checked
  | 61,_=>G61.checked
  | 62,_=>G62.checked
  | 63,_=>G63.checked
  | 64,_=>G64.checked
  | 65,_=>G65.checked
  | 66,_=>G66.checked
  | 67,_=>G67.checked
  | 68,_=>G68.checked
  | 69,_=>G69.checked
  | 70,_=>G70.checked
  | 71,_=>G71.checked
  | 72,_=>G72.checked
  | 73,_=>G73.checked
  | 74,_=>G74.checked
  | 75,_=>G75.checked
  | 76,_=>G76.checked
  | 77,_=>G77.checked
  | 78,_=>G78.checked
  | 79,_=>G79.checked
  | 80,_=>G80.checked
  | 81,_=>G81.checked
  | 82,_=>G82.checked
  | 83,_=>G83.checked
  | 84,_=>G84.checked
  | 85,_=>G85.checked
  | 86,_=>G86.checked
  | 87,_=>G87.checked
  | 88,_=>G88.checked
  | 89,_=>G89.checked
  | 90,_=>G90.checked
  | 91,_=>G91.checked
  | 92,_=>G92.checked
  | 93,_=>G93.checked
  | 94,_=>G94.checked
  | 95,_=>G95.checked
  | 96,_=>G96.checked
  | 97,_=>G97.checked
  | 98,_=>G98.checked
  | 99,_=>G99.checked
  | 100,_=>G100.checked
  | 101,_=>G101.checked
  | 102,_=>G102.checked
  | 103,_=>G103.checked
  | 104,_=>G104.checked
  | 105,_=>G105.checked
  | 106,_=>G106.checked
  | 107,_=>G107.checked
  | 108,_=>G108.checked
  | 109,_=>G109.checked
  | 110,_=>G110.checked
  | 111,_=>G111.checked
  | 112,_=>G112.checked
  | 113,_=>G113.checked
  | 114,_=>G114.checked
  | 115,_=>G115.checked
  | 116,_=>G116.checked
  | 117,_=>G117.checked
  | 118,_=>G118.checked
  | 119,_=>G119.checked
  | 120,_=>G120.checked
  | 121,_=>G121.checked
  | 122,_=>G122.checked
  | 123,_=>G123.checked
  | 124,_=>G124.checked
  | 125,_=>G125.checked
  | 126,_=>G126.checked
  | 127,_=>G127.checked
  | j+128,h=>by omega

theorem recorded_sound (i : ℕ) (h : i<128) : Encloses (cut i) (cut (i+1)) (recorded i) :=
  records i h ▸ groupTotals i h

end LegendreP2.Joint.PrimeSegments
