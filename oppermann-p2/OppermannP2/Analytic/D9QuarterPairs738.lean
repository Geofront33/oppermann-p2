import OppermannP2.Analytic.D9UnitPairs282

/-! Unit-score refunded mass from the shared Z282 bank. -/

namespace OppermannP2.D9Terminal.H738

open Finset SievePointwise FineD9
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)
open UnitPairs282

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2952 (i : ℕ) : ℕ := #[366, 362, 358, 354, 350, 346, 342, 338, 334, 330, 326, 322, 318, 314, 310, 306, 302, 298, 294, 290, 286, 282, 278, 274, 270, 266, 262, 258, 254, 250, 246, 242, 238, 234, 230, 226, 222, 218, 214, 210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 137, 133, 129, 125, 121, 117, 113, 109, 105, 101, 97, 93, 89, 85, 81, 77, 73, 69, 65, 61, 57, 53, 49, 45, 41, 37, 33, 29, 25, 21, 17, 13, 9, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2952 (i : ℕ) : ℕ := rowCredit 2952 2953 1450 (min 919 (prefix2952 i)) i

private theorem chunk2952_0 : ((List.range' 0 4).map selected2952).sum=36405916138 := by
  decide +kernel

private theorem paid2952_4 : (∑ i∈Ico 0 4,selected2952 i)=36405916138 :=
  @append_credit selected2952 0 0 4 0 36405916138 (by decide) (by simp only [Ico_self,sum_empty]) chunk2952_0

private theorem chunk2952_4 : ((List.range' 4 4).map selected2952).sum=32813949774 := by
  decide +kernel

private theorem paid2952_8 : (∑ i∈Ico 0 8,selected2952 i)=69219865912 :=
  @append_credit selected2952 0 4 4 36405916138 32813949774 (by decide) paid2952_4 chunk2952_4

private theorem chunk2952_8 : ((List.range' 8 4).map selected2952).sum=29460636402 := by
  decide +kernel

private theorem paid2952_12 : (∑ i∈Ico 0 12,selected2952 i)=98680502314 :=
  @append_credit selected2952 0 8 4 69219865912 29460636402 (by decide) paid2952_8 chunk2952_8

private theorem chunk2952_12 : ((List.range' 12 4).map selected2952).sum=26333634086 := by
  decide +kernel

private theorem paid2952_16 : (∑ i∈Ico 0 16,selected2952 i)=125014136400 :=
  @append_credit selected2952 0 12 4 98680502314 26333634086 (by decide) paid2952_12 chunk2952_12

private theorem chunk2952_16 : ((List.range' 16 4).map selected2952).sum=23423876779 := by
  decide +kernel

private theorem paid2952_20 : (∑ i∈Ico 0 20,selected2952 i)=148438013179 :=
  @append_credit selected2952 0 16 4 125014136400 23423876779 (by decide) paid2952_16 chunk2952_16

private theorem chunk2952_20 : ((List.range' 20 4).map selected2952).sum=20722234993 := by
  decide +kernel

private theorem paid2952_24 : (∑ i∈Ico 0 24,selected2952 i)=169160248172 :=
  @append_credit selected2952 0 20 4 148438013179 20722234993 (by decide) paid2952_20 chunk2952_20

private theorem chunk2952_24 : ((List.range' 24 4).map selected2952).sum=18218702174 := by
  decide +kernel

private theorem paid2952_28 : (∑ i∈Ico 0 28,selected2952 i)=187378950346 :=
  @append_credit selected2952 0 24 4 169160248172 18218702174 (by decide) paid2952_24 chunk2952_24

private theorem chunk2952_28 : ((List.range' 28 4).map selected2952).sum=15905738421 := by
  decide +kernel

private theorem paid2952_32 : (∑ i∈Ico 0 32,selected2952 i)=203284688767 :=
  @append_credit selected2952 0 28 4 187378950346 15905738421 (by decide) paid2952_28 chunk2952_28

private theorem chunk2952_32 : ((List.range' 32 4).map selected2952).sum=13775910051 := by
  decide +kernel

private theorem paid2952_36 : (∑ i∈Ico 0 36,selected2952 i)=217060598818 :=
  @append_credit selected2952 0 32 4 203284688767 13775910051 (by decide) paid2952_32 chunk2952_32

private theorem chunk2952_36 : ((List.range' 36 4).map selected2952).sum=11821601224 := by
  decide +kernel

private theorem paid2952_40 : (∑ i∈Ico 0 40,selected2952 i)=228882200042 :=
  @append_credit selected2952 0 36 4 217060598818 11821601224 (by decide) paid2952_36 chunk2952_36

private theorem chunk2952_40 : ((List.range' 40 4).map selected2952).sum=10036355302 := by
  decide +kernel

private theorem paid2952_44 : (∑ i∈Ico 0 44,selected2952 i)=238918555344 :=
  @append_credit selected2952 0 40 4 228882200042 10036355302 (by decide) paid2952_40 chunk2952_40

private theorem chunk2952_44 : ((List.range' 44 4).map selected2952).sum=8414286182 := by
  decide +kernel

private theorem paid2952_48 : (∑ i∈Ico 0 48,selected2952 i)=247332841526 :=
  @append_credit selected2952 0 44 4 238918555344 8414286182 (by decide) paid2952_44 chunk2952_44

private theorem chunk2952_48 : ((List.range' 48 4).map selected2952).sum=6949636637 := by
  decide +kernel

private theorem paid2952_52 : (∑ i∈Ico 0 52,selected2952 i)=254282478163 :=
  @append_credit selected2952 0 48 4 247332841526 6949636637 (by decide) paid2952_48 chunk2952_48

private theorem chunk2952_52 : ((List.range' 52 4).map selected2952).sum=5637200829 := by
  decide +kernel

private theorem paid2952_56 : (∑ i∈Ico 0 56,selected2952 i)=259919678992 :=
  @append_credit selected2952 0 52 4 254282478163 5637200829 (by decide) paid2952_52 chunk2952_52

private theorem chunk2952_56 : ((List.range' 56 4).map selected2952).sum=4472308921 := by
  decide +kernel

private theorem paid2952_60 : (∑ i∈Ico 0 60,selected2952 i)=264391987913 :=
  @append_credit selected2952 0 56 4 259919678992 4472308921 (by decide) paid2952_56 chunk2952_56

private theorem chunk2952_60 : ((List.range' 60 4).map selected2952).sum=3450531904 := by
  decide +kernel

private theorem paid2952_64 : (∑ i∈Ico 0 64,selected2952 i)=267842519817 :=
  @append_credit selected2952 0 60 4 264391987913 3450531904 (by decide) paid2952_60 chunk2952_60

private theorem chunk2952_64 : ((List.range' 64 4).map selected2952).sum=2567884810 := by
  decide +kernel

private theorem paid2952_68 : (∑ i∈Ico 0 68,selected2952 i)=270410404627 :=
  @append_credit selected2952 0 64 4 267842519817 2567884810 (by decide) paid2952_64 chunk2952_64

private theorem chunk2952_68 : ((List.range' 68 4).map selected2952).sum=1820738621 := by
  decide +kernel

private theorem paid2952_72 : (∑ i∈Ico 0 72,selected2952 i)=272231143248 :=
  @append_credit selected2952 0 68 4 270410404627 1820738621 (by decide) paid2952_68 chunk2952_68

private theorem chunk2952_72 : ((List.range' 72 4).map selected2952).sum=1205858720 := by
  decide +kernel

private theorem paid2952_76 : (∑ i∈Ico 0 76,selected2952 i)=273437001968 :=
  @append_credit selected2952 0 72 4 272231143248 1205858720 (by decide) paid2952_72 chunk2952_72

private theorem chunk2952_76 : ((List.range' 76 4).map selected2952).sum=720294194 := by
  decide +kernel

private theorem paid2952_80 : (∑ i∈Ico 0 80,selected2952 i)=274157296162 :=
  @append_credit selected2952 0 76 4 273437001968 720294194 (by decide) paid2952_76 chunk2952_76

private theorem chunk2952_80 : ((List.range' 80 4).map selected2952).sum=361490304 := by
  decide +kernel

private theorem paid2952_84 : (∑ i∈Ico 0 84,selected2952 i)=274518786466 :=
  @append_credit selected2952 0 80 4 274157296162 361490304 (by decide) paid2952_80 chunk2952_80

private theorem chunk2952_84 : ((List.range' 84 4).map selected2952).sum=127197845 := by
  decide +kernel

private theorem paid2952_88 : (∑ i∈Ico 0 88,selected2952 i)=274645984311 :=
  @append_credit selected2952 0 84 4 274518786466 127197845 (by decide) paid2952_84 chunk2952_84

private theorem chunk2952_88 : ((List.range' 88 4).map selected2952).sum=15497137 := by
  decide +kernel

private theorem paid2952_92 : (∑ i∈Ico 0 92,selected2952 i)=274661481448 :=
  @append_credit selected2952 0 88 4 274645984311 15497137 (by decide) paid2952_88 chunk2952_88

private theorem chunk2952_92 : ((List.range' 92 4).map selected2952).sum=0 := by
  decide +kernel

private theorem paid2952_96 : (∑ i∈Ico 0 96,selected2952 i)=274661481448 :=
  @append_credit selected2952 0 92 4 274661481448 0 (by decide) paid2952_92 chunk2952_92

private theorem chunk2952_96 : ((List.range' 96 4).map selected2952).sum=0 := by
  decide +kernel

private theorem paid2952_100 : (∑ i∈Ico 0 100,selected2952 i)=274661481448 :=
  @append_credit selected2952 0 96 4 274661481448 0 (by decide) paid2952_96 chunk2952_96

private theorem chunk2952_100 : ((List.range' 100 2).map selected2952).sum=0 := by
  decide +kernel

private theorem paid2952_102 : (∑ i∈Ico 0 102,selected2952 i)=274661481448 :=
  @append_credit selected2952 0 100 2 274661481448 0 (by decide) paid2952_100 chunk2952_100

theorem refund2952 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2952≤((n+1)^2-1)^4) (higher : 2953≤J) :
    (274661481448:ℝ)*1450*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1450 m :=
  @refund_from_read n A 2952 2953 J 1450 919 274661481448 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2952 2953 1450 919 prefix2952
      change (∑ i∈Ico 0 102,selected2952 i) ≤ _ at bound
      rwa [paid2952_102] at bound)

#print axioms refund2952

private def prefix2968 (i : ℕ) : ℕ := #[374, 370, 366, 362, 358, 354, 350, 346, 342, 338, 334, 330, 326, 322, 318, 314, 310, 306, 302, 298, 294, 290, 286, 282, 278, 274, 270, 266, 262, 258, 254, 250, 246, 242, 238, 234, 230, 226, 222, 218, 214, 210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 145, 141, 137, 133, 129, 125, 121, 117, 113, 109, 105, 101, 97, 93, 89, 85, 81, 77, 73, 69, 65, 61, 57, 53, 49, 45, 41, 37, 33, 29, 25, 21, 17, 13, 9, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2968 (i : ℕ) : ℕ := rowCredit 2968 2969 1450 (min 927 (prefix2968 i)) i

private theorem chunk2968_0 : ((List.range' 0 4).map selected2968).sum=37991671177 := by
  decide +kernel

private theorem paid2968_4 : (∑ i∈Ico 0 4,selected2968 i)=37991671177 :=
  @append_credit selected2968 0 0 4 0 37991671177 (by decide) (by simp only [Ico_self,sum_empty]) chunk2968_0

private theorem chunk2968_4 : ((List.range' 4 4).map selected2968).sum=34310638070 := by
  decide +kernel

private theorem paid2968_8 : (∑ i∈Ico 0 8,selected2968 i)=72302309247 :=
  @append_credit selected2968 0 4 4 37991671177 34310638070 (by decide) paid2968_4 chunk2968_4

private theorem chunk2968_8 : ((List.range' 8 4).map selected2968).sum=30870984088 := by
  decide +kernel

private theorem paid2968_12 : (∑ i∈Ico 0 12,selected2968 i)=103173293335 :=
  @append_credit selected2968 0 8 4 72302309247 30870984088 (by decide) paid2968_8 chunk2968_8

private theorem chunk2968_12 : ((List.range' 12 4).map selected2968).sum=27660140005 := by
  decide +kernel

private theorem paid2968_16 : (∑ i∈Ico 0 16,selected2968 i)=130833433340 :=
  @append_credit selected2968 0 12 4 103173293335 27660140005 (by decide) paid2968_12 chunk2968_12

private theorem chunk2968_16 : ((List.range' 16 4).map selected2968).sum=24668938023 := by
  decide +kernel

private theorem paid2968_20 : (∑ i∈Ico 0 20,selected2968 i)=155502371363 :=
  @append_credit selected2968 0 16 4 130833433340 24668938023 (by decide) paid2968_16 chunk2968_16

private theorem chunk2968_20 : ((List.range' 20 4).map selected2968).sum=21888125367 := by
  decide +kernel

private theorem paid2968_24 : (∑ i∈Ico 0 24,selected2968 i)=177390496730 :=
  @append_credit selected2968 0 20 4 155502371363 21888125367 (by decide) paid2968_20 chunk2968_20

private theorem chunk2968_24 : ((List.range' 24 4).map selected2968).sum=19307490526 := by
  decide +kernel

private theorem paid2968_28 : (∑ i∈Ico 0 28,selected2968 i)=196697987256 :=
  @append_credit selected2968 0 24 4 177390496730 19307490526 (by decide) paid2968_24 chunk2968_24

private theorem chunk2968_28 : ((List.range' 28 4).map selected2968).sum=16919393888 := by
  decide +kernel

private theorem paid2968_32 : (∑ i∈Ico 0 32,selected2968 i)=213617381144 :=
  @append_credit selected2968 0 28 4 196697987256 16919393888 (by decide) paid2968_28 chunk2968_28

private theorem chunk2968_32 : ((List.range' 32 4).map selected2968).sum=14716287084 := by
  decide +kernel

private theorem paid2968_36 : (∑ i∈Ico 0 36,selected2968 i)=228333668228 :=
  @append_credit selected2968 0 32 4 213617381144 14716287084 (by decide) paid2968_32 chunk2968_32

private theorem chunk2968_36 : ((List.range' 36 4).map selected2968).sum=12690393774 := by
  decide +kernel

private theorem paid2968_40 : (∑ i∈Ico 0 40,selected2968 i)=241024062002 :=
  @append_credit selected2968 0 36 4 228333668228 12690393774 (by decide) paid2968_36 chunk2968_36

private theorem chunk2968_40 : ((List.range' 40 4).map selected2968).sum=10835139993 := by
  decide +kernel

private theorem paid2968_44 : (∑ i∈Ico 0 44,selected2968 i)=251859201995 :=
  @append_credit selected2968 0 40 4 241024062002 10835139993 (by decide) paid2968_40 chunk2968_40

private theorem chunk2968_44 : ((List.range' 44 4).map selected2968).sum=9144535532 := by
  decide +kernel

private theorem paid2968_48 : (∑ i∈Ico 0 48,selected2968 i)=261003737527 :=
  @append_credit selected2968 0 44 4 251859201995 9144535532 (by decide) paid2968_44 chunk2968_44

private theorem chunk2968_48 : ((List.range' 48 4).map selected2968).sum=7612696485 := by
  decide +kernel

private theorem paid2968_52 : (∑ i∈Ico 0 52,selected2968 i)=268616434012 :=
  @append_credit selected2968 0 48 4 261003737527 7612696485 (by decide) paid2968_48 chunk2968_48

private theorem chunk2968_52 : ((List.range' 52 4).map selected2968).sum=6234298836 := by
  decide +kernel

private theorem paid2968_56 : (∑ i∈Ico 0 56,selected2968 i)=274850732848 :=
  @append_credit selected2968 0 52 4 268616434012 6234298836 (by decide) paid2968_52 chunk2968_52

private theorem chunk2968_56 : ((List.range' 56 4).map selected2968).sum=5004569090 := by
  decide +kernel

private theorem paid2968_60 : (∑ i∈Ico 0 60,selected2968 i)=279855301938 :=
  @append_credit selected2968 0 56 4 274850732848 5004569090 (by decide) paid2968_56 chunk2968_56

private theorem chunk2968_60 : ((List.range' 60 4).map selected2968).sum=3918959446 := by
  decide +kernel

private theorem paid2968_64 : (∑ i∈Ico 0 64,selected2968 i)=283774261384 :=
  @append_credit selected2968 0 60 4 279855301938 3918959446 (by decide) paid2968_60 chunk2968_60

private theorem chunk2968_64 : ((List.range' 64 4).map selected2968).sum=2973373617 := by
  decide +kernel

private theorem paid2968_68 : (∑ i∈Ico 0 68,selected2968 i)=286747635001 :=
  @append_credit selected2968 0 64 4 283774261384 2973373617 (by decide) paid2968_64 chunk2968_64

private theorem chunk2968_68 : ((List.range' 68 4).map selected2968).sum=2164068231 := by
  decide +kernel

private theorem paid2968_72 : (∑ i∈Ico 0 72,selected2968 i)=288911703232 :=
  @append_credit selected2968 0 68 4 286747635001 2164068231 (by decide) paid2968_68 chunk2968_68

private theorem chunk2968_72 : ((List.range' 72 4).map selected2968).sum=1487700899 := by
  decide +kernel

private theorem paid2968_76 : (∑ i∈Ico 0 76,selected2968 i)=290399404131 :=
  @append_credit selected2968 0 72 4 288911703232 1487700899 (by decide) paid2968_72 chunk2968_72

private theorem chunk2968_76 : ((List.range' 76 4).map selected2968).sum=941198406 := by
  decide +kernel

private theorem paid2968_80 : (∑ i∈Ico 0 80,selected2968 i)=291340602537 :=
  @append_credit selected2968 0 76 4 290399404131 941198406 (by decide) paid2968_76 chunk2968_76

private theorem chunk2968_80 : ((List.range' 80 4).map selected2968).sum=521893270 := by
  decide +kernel

private theorem paid2968_84 : (∑ i∈Ico 0 84,selected2968 i)=291862495807 :=
  @append_credit selected2968 0 80 4 291340602537 521893270 (by decide) paid2968_80 chunk2968_80

private theorem chunk2968_84 : ((List.range' 84 4).map selected2968).sum=227416076 := by
  decide +kernel

private theorem paid2968_88 : (∑ i∈Ico 0 88,selected2968 i)=292089911883 :=
  @append_credit selected2968 0 84 4 291862495807 227416076 (by decide) paid2968_84 chunk2968_84

private theorem chunk2968_88 : ((List.range' 88 4).map selected2968).sum=55720057 := by
  decide +kernel

private theorem paid2968_92 : (∑ i∈Ico 0 92,selected2968 i)=292145631940 :=
  @append_credit selected2968 0 88 4 292089911883 55720057 (by decide) paid2968_88 chunk2968_88

private theorem chunk2968_92 : ((List.range' 92 4).map selected2968).sum=1366370 := by
  decide +kernel

private theorem paid2968_96 : (∑ i∈Ico 0 96,selected2968 i)=292146998310 :=
  @append_credit selected2968 0 92 4 292145631940 1366370 (by decide) paid2968_92 chunk2968_92

private theorem chunk2968_96 : ((List.range' 96 4).map selected2968).sum=0 := by
  decide +kernel

private theorem paid2968_100 : (∑ i∈Ico 0 100,selected2968 i)=292146998310 :=
  @append_credit selected2968 0 96 4 292146998310 0 (by decide) paid2968_96 chunk2968_96

private theorem chunk2968_100 : ((List.range' 100 2).map selected2968).sum=0 := by
  decide +kernel

private theorem paid2968_102 : (∑ i∈Ico 0 102,selected2968 i)=292146998310 :=
  @append_credit selected2968 0 100 2 292146998310 0 (by decide) paid2968_100 chunk2968_100

theorem refund2968 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2968≤((n+1)^2-1)^4) (higher : 2969≤J) :
    (292146998310:ℝ)*1450*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1450 m :=
  @refund_from_read n A 2968 2969 J 1450 927 292146998310 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2968 2969 1450 927 prefix2968
      change (∑ i∈Ico 0 102,selected2968 i) ≤ _ at bound
      rwa [paid2968_102] at bound)

#print axioms refund2968

end OppermannP2.D9Terminal.H738
