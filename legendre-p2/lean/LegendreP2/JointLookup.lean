module

public import LegendreP2.JointTrace24
public import LegendreP2.JointLookupCode

@[expose] public section

namespace LegendreP2.Joint.Packed
open FiniteSieve
open BuchstabRead (Words)
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
noncomputable section

noncomputable def snapshot : ℕ→State
  | 0=>Seed.output
  | 1=>S0.output
  | 2=>S1.output
  | 3=>S2.output
  | 4=>S3.output
  | 5=>S4.output
  | 6=>S5.output
  | 7=>S6.output
  | 8=>S7.output
  | 9=>S8.output
  | 10=>S9.output
  | 11=>S10.output
  | 12=>S11.output
  | 13=>S12.output
  | 14=>S13.output
  | 15=>S14.output
  | 16=>S15.output
  | 17=>S16.output
  | 18=>S17.output
  | 19=>S18.output
  | 20=>S19.output
  | 21=>S20.output
  | 22=>S21.output
  | 23=>S22.output
  | 24=>S23.output
  | 25=>S24.output
  | 26=>S25.output
  | 27=>S26.output
  | 28=>S27.output
  | 29=>S28.output
  | 30=>S29.output
  | 31=>S30.output
  | 32=>S31.output
  | 33=>S32.output
  | 34=>S33.output
  | 35=>S34.output
  | 36=>S35.output
  | 37=>S36.output
  | 38=>S37.output
  | 39=>S38.output
  | 40=>S39.output
  | 41=>S40.output
  | 42=>S41.output
  | 43=>S42.output
  | 44=>S43.output
  | 45=>S44.output
  | 46=>S45.output
  | 47=>S46.output
  | 48=>S47.output
  | 49=>S48.output
  | 50=>S49.output
  | 51=>S50.output
  | 52=>S51.output
  | 53=>S52.output
  | 54=>S53.output
  | 55=>S54.output
  | 56=>S55.output
  | 57=>S56.output
  | 58=>S57.output
  | 59=>S58.output
  | 60=>S59.output
  | 61=>S60.output
  | 62=>S61.output
  | 63=>S62.output
  | 64=>S63.output
  | 65=>S64.output
  | 66=>S65.output
  | 67=>S66.output
  | 68=>S67.output
  | 69=>S68.output
  | 70=>S69.output
  | 71=>S70.output
  | 72=>S71.output
  | 73=>S72.output
  | 74=>S73.output
  | 75=>S74.output
  | 76=>S75.output
  | 77=>S76.output
  | 78=>S77.output
  | 79=>S78.output
  | 80=>S79.output
  | 81=>S80.output
  | 82=>S81.output
  | 83=>S82.output
  | 84=>S83.output
  | 85=>S84.output
  | 86=>S85.output
  | 87=>S86.output
  | 88=>S87.output
  | 89=>S88.output
  | 90=>S89.output
  | 91=>S90.output
  | 92=>S91.output
  | 93=>S92.output
  | 94=>S93.output
  | 95=>S94.output
  | 96=>S95.output
  | _=>Seed.output

theorem snapshot_next : ∀i<96, update Greaves.Joint25600.Hard7.output (snapshot i) (group i)=some (snapshot (i+1))
  | 0,_=>S0.transition
  | 1,_=>S1.transition
  | 2,_=>S2.transition
  | 3,_=>S3.transition
  | 4,_=>S4.transition
  | 5,_=>S5.transition
  | 6,_=>S6.transition
  | 7,_=>S7.transition
  | 8,_=>S8.transition
  | 9,_=>S9.transition
  | 10,_=>S10.transition
  | 11,_=>S11.transition
  | 12,_=>S12.transition
  | 13,_=>S13.transition
  | 14,_=>S14.transition
  | 15,_=>S15.transition
  | 16,_=>S16.transition
  | 17,_=>S17.transition
  | 18,_=>S18.transition
  | 19,_=>S19.transition
  | 20,_=>S20.transition
  | 21,_=>S21.transition
  | 22,_=>S22.transition
  | 23,_=>S23.transition
  | 24,_=>S24.transition
  | 25,_=>S25.transition
  | 26,_=>S26.transition
  | 27,_=>S27.transition
  | 28,_=>S28.transition
  | 29,_=>S29.transition
  | 30,_=>S30.transition
  | 31,_=>S31.transition
  | 32,_=>S32.transition
  | 33,_=>S33.transition
  | 34,_=>S34.transition
  | 35,_=>S35.transition
  | 36,_=>S36.transition
  | 37,_=>S37.transition
  | 38,_=>S38.transition
  | 39,_=>S39.transition
  | 40,_=>S40.transition
  | 41,_=>S41.transition
  | 42,_=>S42.transition
  | 43,_=>S43.transition
  | 44,_=>S44.transition
  | 45,_=>S45.transition
  | 46,_=>S46.transition
  | 47,_=>S47.transition
  | 48,_=>S48.transition
  | 49,_=>S49.transition
  | 50,_=>S50.transition
  | 51,_=>S51.transition
  | 52,_=>S52.transition
  | 53,_=>S53.transition
  | 54,_=>S54.transition
  | 55,_=>S55.transition
  | 56,_=>S56.transition
  | 57,_=>S57.transition
  | 58,_=>S58.transition
  | 59,_=>S59.transition
  | 60,_=>S60.transition
  | 61,_=>S61.transition
  | 62,_=>S62.transition
  | 63,_=>S63.transition
  | 64,_=>S64.transition
  | 65,_=>S65.transition
  | 66,_=>S66.transition
  | 67,_=>S67.transition
  | 68,_=>S68.transition
  | 69,_=>S69.transition
  | 70,_=>S70.transition
  | 71,_=>S71.transition
  | 72,_=>S72.transition
  | 73,_=>S73.transition
  | 74,_=>S74.transition
  | 75,_=>S75.transition
  | 76,_=>S76.transition
  | 77,_=>S77.transition
  | 78,_=>S78.transition
  | 79,_=>S79.transition
  | 80,_=>S80.transition
  | 81,_=>S81.transition
  | 82,_=>S82.transition
  | 83,_=>S83.transition
  | 84,_=>S84.transition
  | 85,_=>S85.transition
  | 86,_=>S86.transition
  | 87,_=>S87.transition
  | 88,_=>S88.transition
  | 89,_=>S89.transition
  | 90,_=>S90.transition
  | 91,_=>S91.transition
  | 92,_=>S92.transition
  | 93,_=>S93.transition
  | 94,_=>S94.transition
  | 95,_=>S95.transition
  | n+96,h=>by omega

def tree0 : Words:=jointWordTree% Seed.output.up₀
private theorem tree0_ok : tree0.value=Seed.output.up₀ := rfl
def tree1 : Words:=jointWordTree% S0.output.up₀
private theorem tree1_ok : tree1.value=S0.output.up₀ := rfl
def tree2 : Words:=jointWordTree% S1.output.up₀
private theorem tree2_ok : tree2.value=S1.output.up₀ := rfl
def tree3 : Words:=jointWordTree% S2.output.up₀
private theorem tree3_ok : tree3.value=S2.output.up₀ := rfl
def tree4 : Words:=jointWordTree% S3.output.up₀
private theorem tree4_ok : tree4.value=S3.output.up₀ := rfl
def tree5 : Words:=jointWordTree% S4.output.up₀
private theorem tree5_ok : tree5.value=S4.output.up₀ := rfl
def tree6 : Words:=jointWordTree% S5.output.up₀
private theorem tree6_ok : tree6.value=S5.output.up₀ := rfl
def tree7 : Words:=jointWordTree% S6.output.up₀
private theorem tree7_ok : tree7.value=S6.output.up₀ := rfl
def tree8 : Words:=jointWordTree% S7.output.up₀
private theorem tree8_ok : tree8.value=S7.output.up₀ := rfl
def tree9 : Words:=jointWordTree% S8.output.up₀
private theorem tree9_ok : tree9.value=S8.output.up₀ := rfl
def tree10 : Words:=jointWordTree% S9.output.up₀
private theorem tree10_ok : tree10.value=S9.output.up₀ := rfl
def tree11 : Words:=jointWordTree% S10.output.up₀
private theorem tree11_ok : tree11.value=S10.output.up₀ := rfl
def tree12 : Words:=jointWordTree% S11.output.up₀
private theorem tree12_ok : tree12.value=S11.output.up₀ := rfl
def tree13 : Words:=jointWordTree% S12.output.up₀
private theorem tree13_ok : tree13.value=S12.output.up₀ := rfl
def tree14 : Words:=jointWordTree% S13.output.up₀
private theorem tree14_ok : tree14.value=S13.output.up₀ := rfl
def tree15 : Words:=jointWordTree% S14.output.up₀
private theorem tree15_ok : tree15.value=S14.output.up₀ := rfl
def tree16 : Words:=jointWordTree% S15.output.up₀
private theorem tree16_ok : tree16.value=S15.output.up₀ := rfl
def tree17 : Words:=jointWordTree% S16.output.up₀
private theorem tree17_ok : tree17.value=S16.output.up₀ := rfl
def tree18 : Words:=jointWordTree% S17.output.up₀
private theorem tree18_ok : tree18.value=S17.output.up₀ := rfl
def tree19 : Words:=jointWordTree% S18.output.up₀
private theorem tree19_ok : tree19.value=S18.output.up₀ := rfl
def tree20 : Words:=jointWordTree% S19.output.up₀
private theorem tree20_ok : tree20.value=S19.output.up₀ := rfl
def tree21 : Words:=jointWordTree% S20.output.up₀
private theorem tree21_ok : tree21.value=S20.output.up₀ := rfl
def tree22 : Words:=jointWordTree% S21.output.up₀
private theorem tree22_ok : tree22.value=S21.output.up₀ := rfl
def tree23 : Words:=jointWordTree% S22.output.up₀
private theorem tree23_ok : tree23.value=S22.output.up₀ := rfl
def tree24 : Words:=jointWordTree% S23.output.up₀
private theorem tree24_ok : tree24.value=S23.output.up₀ := rfl
def tree25 : Words:=jointWordTree% S24.output.up₀
private theorem tree25_ok : tree25.value=S24.output.up₀ := rfl
def tree26 : Words:=jointWordTree% S25.output.up₀
private theorem tree26_ok : tree26.value=S25.output.up₀ := rfl
def tree27 : Words:=jointWordTree% S26.output.up₀
private theorem tree27_ok : tree27.value=S26.output.up₀ := rfl
def tree28 : Words:=jointWordTree% S27.output.up₀
private theorem tree28_ok : tree28.value=S27.output.up₀ := rfl
def tree29 : Words:=jointWordTree% S28.output.up₀
private theorem tree29_ok : tree29.value=S28.output.up₀ := rfl
def tree30 : Words:=jointWordTree% S29.output.up₀
private theorem tree30_ok : tree30.value=S29.output.up₀ := rfl
def tree31 : Words:=jointWordTree% S30.output.up₀
private theorem tree31_ok : tree31.value=S30.output.up₀ := rfl
def tree32 : Words:=jointWordTree% S31.output.up₀
private theorem tree32_ok : tree32.value=S31.output.up₀ := rfl
def tree33 : Words:=jointWordTree% S32.output.up₀
private theorem tree33_ok : tree33.value=S32.output.up₀ := rfl
def tree34 : Words:=jointWordTree% S33.output.up₀
private theorem tree34_ok : tree34.value=S33.output.up₀ := rfl
def tree35 : Words:=jointWordTree% S34.output.up₀
private theorem tree35_ok : tree35.value=S34.output.up₀ := rfl
def tree36 : Words:=jointWordTree% S35.output.up₀
private theorem tree36_ok : tree36.value=S35.output.up₀ := rfl
def tree37 : Words:=jointWordTree% S36.output.up₀
private theorem tree37_ok : tree37.value=S36.output.up₀ := rfl
def tree38 : Words:=jointWordTree% S37.output.up₀
private theorem tree38_ok : tree38.value=S37.output.up₀ := rfl
def tree39 : Words:=jointWordTree% S38.output.up₀
private theorem tree39_ok : tree39.value=S38.output.up₀ := rfl
def tree40 : Words:=jointWordTree% S39.output.up₀
private theorem tree40_ok : tree40.value=S39.output.up₀ := rfl
def tree41 : Words:=jointWordTree% S40.output.up₀
private theorem tree41_ok : tree41.value=S40.output.up₀ := rfl
def tree42 : Words:=jointWordTree% S41.output.up₀
private theorem tree42_ok : tree42.value=S41.output.up₀ := rfl
def tree43 : Words:=jointWordTree% S42.output.up₀
private theorem tree43_ok : tree43.value=S42.output.up₀ := rfl
def tree44 : Words:=jointWordTree% S43.output.up₀
private theorem tree44_ok : tree44.value=S43.output.up₀ := rfl
def tree45 : Words:=jointWordTree% S44.output.up₀
private theorem tree45_ok : tree45.value=S44.output.up₀ := rfl
def tree46 : Words:=jointWordTree% S45.output.up₀
private theorem tree46_ok : tree46.value=S45.output.up₀ := rfl
def tree47 : Words:=jointWordTree% S46.output.up₀
private theorem tree47_ok : tree47.value=S46.output.up₀ := rfl
def tree48 : Words:=jointWordTree% S47.output.up₀
private theorem tree48_ok : tree48.value=S47.output.up₀ := rfl
def tree49 : Words:=jointWordTree% S48.output.up₀
private theorem tree49_ok : tree49.value=S48.output.up₀ := rfl
def tree50 : Words:=jointWordTree% S49.output.up₀
private theorem tree50_ok : tree50.value=S49.output.up₀ := rfl
def tree51 : Words:=jointWordTree% S50.output.up₀
private theorem tree51_ok : tree51.value=S50.output.up₀ := rfl
def tree52 : Words:=jointWordTree% S51.output.up₀
private theorem tree52_ok : tree52.value=S51.output.up₀ := rfl
def tree53 : Words:=jointWordTree% S52.output.up₀
private theorem tree53_ok : tree53.value=S52.output.up₀ := rfl
def tree54 : Words:=jointWordTree% S53.output.up₀
private theorem tree54_ok : tree54.value=S53.output.up₀ := rfl
def tree55 : Words:=jointWordTree% S54.output.up₀
private theorem tree55_ok : tree55.value=S54.output.up₀ := rfl
def tree56 : Words:=jointWordTree% S55.output.up₀
private theorem tree56_ok : tree56.value=S55.output.up₀ := rfl
def tree57 : Words:=jointWordTree% S56.output.up₀
private theorem tree57_ok : tree57.value=S56.output.up₀ := rfl
def tree58 : Words:=jointWordTree% S57.output.up₀
private theorem tree58_ok : tree58.value=S57.output.up₀ := rfl
def tree59 : Words:=jointWordTree% S58.output.up₀
private theorem tree59_ok : tree59.value=S58.output.up₀ := rfl
def tree60 : Words:=jointWordTree% S59.output.up₀
private theorem tree60_ok : tree60.value=S59.output.up₀ := rfl
def tree61 : Words:=jointWordTree% S60.output.up₀
private theorem tree61_ok : tree61.value=S60.output.up₀ := rfl
def tree62 : Words:=jointWordTree% S61.output.up₀
private theorem tree62_ok : tree62.value=S61.output.up₀ := rfl
def tree63 : Words:=jointWordTree% S62.output.up₀
private theorem tree63_ok : tree63.value=S62.output.up₀ := rfl
def tree64 : Words:=jointWordTree% S63.output.up₀
private theorem tree64_ok : tree64.value=S63.output.up₀ := rfl
def tree65 : Words:=jointWordTree% S64.output.up₀
private theorem tree65_ok : tree65.value=S64.output.up₀ := rfl
def tree66 : Words:=jointWordTree% S65.output.up₀
private theorem tree66_ok : tree66.value=S65.output.up₀ := rfl
def tree67 : Words:=jointWordTree% S66.output.up₀
private theorem tree67_ok : tree67.value=S66.output.up₀ := rfl
def tree68 : Words:=jointWordTree% S67.output.up₀
private theorem tree68_ok : tree68.value=S67.output.up₀ := rfl
def tree69 : Words:=jointWordTree% S68.output.up₀
private theorem tree69_ok : tree69.value=S68.output.up₀ := rfl
def tree70 : Words:=jointWordTree% S69.output.up₀
private theorem tree70_ok : tree70.value=S69.output.up₀ := rfl
def tree71 : Words:=jointWordTree% S70.output.up₀
private theorem tree71_ok : tree71.value=S70.output.up₀ := rfl
def tree72 : Words:=jointWordTree% S71.output.up₀
private theorem tree72_ok : tree72.value=S71.output.up₀ := rfl
def tree73 : Words:=jointWordTree% S72.output.up₀
private theorem tree73_ok : tree73.value=S72.output.up₀ := rfl
def tree74 : Words:=jointWordTree% S73.output.up₀
private theorem tree74_ok : tree74.value=S73.output.up₀ := rfl
def tree75 : Words:=jointWordTree% S74.output.up₀
private theorem tree75_ok : tree75.value=S74.output.up₀ := rfl
def tree76 : Words:=jointWordTree% S75.output.up₀
private theorem tree76_ok : tree76.value=S75.output.up₀ := rfl
def tree77 : Words:=jointWordTree% S76.output.up₀
private theorem tree77_ok : tree77.value=S76.output.up₀ := rfl
def tree78 : Words:=jointWordTree% S77.output.up₀
private theorem tree78_ok : tree78.value=S77.output.up₀ := rfl
def tree79 : Words:=jointWordTree% S78.output.up₀
private theorem tree79_ok : tree79.value=S78.output.up₀ := rfl
def tree80 : Words:=jointWordTree% S79.output.up₀
private theorem tree80_ok : tree80.value=S79.output.up₀ := rfl
def tree81 : Words:=jointWordTree% S80.output.up₀
private theorem tree81_ok : tree81.value=S80.output.up₀ := rfl
def tree82 : Words:=jointWordTree% S81.output.up₀
private theorem tree82_ok : tree82.value=S81.output.up₀ := rfl
def tree83 : Words:=jointWordTree% S82.output.up₀
private theorem tree83_ok : tree83.value=S82.output.up₀ := rfl
def tree84 : Words:=jointWordTree% S83.output.up₀
private theorem tree84_ok : tree84.value=S83.output.up₀ := rfl
def tree85 : Words:=jointWordTree% S84.output.up₀
private theorem tree85_ok : tree85.value=S84.output.up₀ := rfl
def tree86 : Words:=jointWordTree% S85.output.up₀
private theorem tree86_ok : tree86.value=S85.output.up₀ := rfl
def tree87 : Words:=jointWordTree% S86.output.up₀
private theorem tree87_ok : tree87.value=S86.output.up₀ := rfl
def tree88 : Words:=jointWordTree% S87.output.up₀
private theorem tree88_ok : tree88.value=S87.output.up₀ := rfl
def tree89 : Words:=jointWordTree% S88.output.up₀
private theorem tree89_ok : tree89.value=S88.output.up₀ := rfl
def tree90 : Words:=jointWordTree% S89.output.up₀
private theorem tree90_ok : tree90.value=S89.output.up₀ := rfl
def tree91 : Words:=jointWordTree% S90.output.up₀
private theorem tree91_ok : tree91.value=S90.output.up₀ := rfl
def tree92 : Words:=jointWordTree% S91.output.up₀
private theorem tree92_ok : tree92.value=S91.output.up₀ := rfl
def tree93 : Words:=jointWordTree% S92.output.up₀
private theorem tree93_ok : tree93.value=S92.output.up₀ := rfl
def tree94 : Words:=jointWordTree% S93.output.up₀
private theorem tree94_ok : tree94.value=S93.output.up₀ := rfl
def tree95 : Words:=jointWordTree% S94.output.up₀
private theorem tree95_ok : tree95.value=S94.output.up₀ := rfl
def tree96 : Words:=jointWordTree% S95.output.up₀
private theorem tree96_ok : tree96.value=S95.output.up₀ := rfl

def stageTree : ℕ→Words
  | 0=>tree0
  | 1=>tree1
  | 2=>tree2
  | 3=>tree3
  | 4=>tree4
  | 5=>tree5
  | 6=>tree6
  | 7=>tree7
  | 8=>tree8
  | 9=>tree9
  | 10=>tree10
  | 11=>tree11
  | 12=>tree12
  | 13=>tree13
  | 14=>tree14
  | 15=>tree15
  | 16=>tree16
  | 17=>tree17
  | 18=>tree18
  | 19=>tree19
  | 20=>tree20
  | 21=>tree21
  | 22=>tree22
  | 23=>tree23
  | 24=>tree24
  | 25=>tree25
  | 26=>tree26
  | 27=>tree27
  | 28=>tree28
  | 29=>tree29
  | 30=>tree30
  | 31=>tree31
  | 32=>tree32
  | 33=>tree33
  | 34=>tree34
  | 35=>tree35
  | 36=>tree36
  | 37=>tree37
  | 38=>tree38
  | 39=>tree39
  | 40=>tree40
  | 41=>tree41
  | 42=>tree42
  | 43=>tree43
  | 44=>tree44
  | 45=>tree45
  | 46=>tree46
  | 47=>tree47
  | 48=>tree48
  | 49=>tree49
  | 50=>tree50
  | 51=>tree51
  | 52=>tree52
  | 53=>tree53
  | 54=>tree54
  | 55=>tree55
  | 56=>tree56
  | 57=>tree57
  | 58=>tree58
  | 59=>tree59
  | 60=>tree60
  | 61=>tree61
  | 62=>tree62
  | 63=>tree63
  | 64=>tree64
  | 65=>tree65
  | 66=>tree66
  | 67=>tree67
  | 68=>tree68
  | 69=>tree69
  | 70=>tree70
  | 71=>tree71
  | 72=>tree72
  | 73=>tree73
  | 74=>tree74
  | 75=>tree75
  | 76=>tree76
  | 77=>tree77
  | 78=>tree78
  | 79=>tree79
  | 80=>tree80
  | 81=>tree81
  | 82=>tree82
  | 83=>tree83
  | 84=>tree84
  | 85=>tree85
  | 86=>tree86
  | 87=>tree87
  | 88=>tree88
  | 89=>tree89
  | 90=>tree90
  | 91=>tree91
  | 92=>tree92
  | 93=>tree93
  | 94=>tree94
  | 95=>tree95
  | 96=>tree96
  | _=>tree0

theorem stage_value : ∀i, (stageTree i).value=(snapshot i).up₀
  | 0=>tree0_ok
  | 1=>tree1_ok
  | 2=>tree2_ok
  | 3=>tree3_ok
  | 4=>tree4_ok
  | 5=>tree5_ok
  | 6=>tree6_ok
  | 7=>tree7_ok
  | 8=>tree8_ok
  | 9=>tree9_ok
  | 10=>tree10_ok
  | 11=>tree11_ok
  | 12=>tree12_ok
  | 13=>tree13_ok
  | 14=>tree14_ok
  | 15=>tree15_ok
  | 16=>tree16_ok
  | 17=>tree17_ok
  | 18=>tree18_ok
  | 19=>tree19_ok
  | 20=>tree20_ok
  | 21=>tree21_ok
  | 22=>tree22_ok
  | 23=>tree23_ok
  | 24=>tree24_ok
  | 25=>tree25_ok
  | 26=>tree26_ok
  | 27=>tree27_ok
  | 28=>tree28_ok
  | 29=>tree29_ok
  | 30=>tree30_ok
  | 31=>tree31_ok
  | 32=>tree32_ok
  | 33=>tree33_ok
  | 34=>tree34_ok
  | 35=>tree35_ok
  | 36=>tree36_ok
  | 37=>tree37_ok
  | 38=>tree38_ok
  | 39=>tree39_ok
  | 40=>tree40_ok
  | 41=>tree41_ok
  | 42=>tree42_ok
  | 43=>tree43_ok
  | 44=>tree44_ok
  | 45=>tree45_ok
  | 46=>tree46_ok
  | 47=>tree47_ok
  | 48=>tree48_ok
  | 49=>tree49_ok
  | 50=>tree50_ok
  | 51=>tree51_ok
  | 52=>tree52_ok
  | 53=>tree53_ok
  | 54=>tree54_ok
  | 55=>tree55_ok
  | 56=>tree56_ok
  | 57=>tree57_ok
  | 58=>tree58_ok
  | 59=>tree59_ok
  | 60=>tree60_ok
  | 61=>tree61_ok
  | 62=>tree62_ok
  | 63=>tree63_ok
  | 64=>tree64_ok
  | 65=>tree65_ok
  | 66=>tree66_ok
  | 67=>tree67_ok
  | 68=>tree68_ok
  | 69=>tree69_ok
  | 70=>tree70_ok
  | 71=>tree71_ok
  | 72=>tree72_ok
  | 73=>tree73_ok
  | 74=>tree74_ok
  | 75=>tree75_ok
  | 76=>tree76_ok
  | 77=>tree77_ok
  | 78=>tree78_ok
  | 79=>tree79_ok
  | 80=>tree80_ok
  | 81=>tree81_ok
  | 82=>tree82_ok
  | 83=>tree83_ok
  | 84=>tree84_ok
  | 85=>tree85_ok
  | 86=>tree86_ok
  | 87=>tree87_ok
  | 88=>tree88_ok
  | 89=>tree89_ok
  | 90=>tree90_ok
  | 91=>tree91_ok
  | 92=>tree92_ok
  | 93=>tree93_ok
  | 94=>tree94_ok
  | 95=>tree95_ok
  | 96=>tree96_ok
  | _+97=>tree0_ok

def proposed (low k : ℕ) : ℕ := match low with
  | 20736=>(jointPick% 20736) k
  | 20800=>(jointPick% 20800) k
  | 20864=>(jointPick% 20864) k
  | 20928=>(jointPick% 20928) k
  | 20992=>(jointPick% 20992) k
  | _=>0

def pick (low k : ℕ) := let i:=proposed low k; if i≤96 ∧ level i≤k then i else 0
def index (low k : ℕ) := (k+4)/4+(E-low)/4
def price (low k : ℕ) := Elementary.up (((stageTree (pick low k)).cell (index low k):ℤ)-bias).toNat (low+64-336)
theorem pick_ok (low k : ℕ) (hk : 2048≤k) : pick low k≤96 ∧ level (pick low k)≤k := by
  by_cases ok : proposed low k≤96 ∧ level (proposed low k)≤k
  · simpa only [pick,if_pos ok] using ok
  · simp only [pick,if_neg ok];exact ⟨by decide,hk⟩

theorem lookup (low k : ℕ) : (stageTree (pick low k)).cell (index low k)=SimdWords.digit (snapshot (pick low k)).up₀ (index low k) := by rw [Words.cell_eq,stage_value]

end
end LegendreP2.Joint.Packed
