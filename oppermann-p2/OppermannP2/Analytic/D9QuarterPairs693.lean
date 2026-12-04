import OppermannP2.Analytic.D9UnitPairs282

/-! Unit-score refunded mass from the shared Z282 bank. -/

namespace OppermannP2.D9Terminal.H693

open Finset SievePointwise FineD9
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)
open UnitPairs282

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2772 (i : ℕ) : ℕ := #[276, 272, 268, 264, 260, 256, 252, 248, 244, 240, 236, 232, 228, 224, 220, 216, 212, 208, 204, 200, 196, 192, 188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 124, 120, 116, 112, 108, 104, 100, 96, 92, 88, 84, 80, 76, 72, 68, 64, 60, 56, 52, 47, 43, 39, 35, 31, 27, 23, 19, 15, 11, 7, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2772 (i : ℕ) : ℕ := rowCredit 2772 2773 1364 (min 829 (prefix2772 i)) i

private theorem chunk2772_0 : ((List.range' 0 4).map selected2772).sum=24685216154 := by
  decide +kernel

private theorem paid2772_4 : (∑ i∈Ico 0 4,selected2772 i)=24685216154 :=
  @append_credit selected2772 0 0 4 0 24685216154 (by decide) (by simp only [Ico_self,sum_empty]) chunk2772_0

private theorem chunk2772_4 : ((List.range' 4 4).map selected2772).sum=21588068391 := by
  decide +kernel

private theorem paid2772_8 : (∑ i∈Ico 0 8,selected2772 i)=46273284545 :=
  @append_credit selected2772 0 4 4 24685216154 21588068391 (by decide) paid2772_4 chunk2772_4

private theorem chunk2772_8 : ((List.range' 8 4).map selected2772).sum=18737777633 := by
  decide +kernel

private theorem paid2772_12 : (∑ i∈Ico 0 12,selected2772 i)=65011062178 :=
  @append_credit selected2772 0 8 4 46273284545 18737777633 (by decide) paid2772_8 chunk2772_8

private theorem chunk2772_12 : ((List.range' 12 4).map selected2772).sum=16122865148 := by
  decide +kernel

private theorem paid2772_16 : (∑ i∈Ico 0 16,selected2772 i)=81133927326 :=
  @append_credit selected2772 0 12 4 65011062178 16122865148 (by decide) paid2772_12 chunk2772_12

private theorem chunk2772_16 : ((List.range' 16 4).map selected2772).sum=13734275235 := by
  decide +kernel

private theorem paid2772_20 : (∑ i∈Ico 0 20,selected2772 i)=94868202561 :=
  @append_credit selected2772 0 16 4 81133927326 13734275235 (by decide) paid2772_16 chunk2772_16

private theorem chunk2772_20 : ((List.range' 20 4).map selected2772).sum=11563129158 := by
  decide +kernel

private theorem paid2772_24 : (∑ i∈Ico 0 24,selected2772 i)=106431331719 :=
  @append_credit selected2772 0 20 4 94868202561 11563129158 (by decide) paid2772_20 chunk2772_20

private theorem chunk2772_24 : ((List.range' 24 4).map selected2772).sum=9600407942 := by
  decide +kernel

private theorem paid2772_28 : (∑ i∈Ico 0 28,selected2772 i)=116031739661 :=
  @append_credit selected2772 0 24 4 106431331719 9600407942 (by decide) paid2772_24 chunk2772_24

private theorem chunk2772_28 : ((List.range' 28 4).map selected2772).sum=7838826909 := by
  decide +kernel

private theorem paid2772_32 : (∑ i∈Ico 0 32,selected2772 i)=123870566570 :=
  @append_credit selected2772 0 28 4 116031739661 7838826909 (by decide) paid2772_28 chunk2772_28

private theorem chunk2772_32 : ((List.range' 32 4).map selected2772).sum=6271405941 := by
  decide +kernel

private theorem paid2772_36 : (∑ i∈Ico 0 36,selected2772 i)=130141972511 :=
  @append_credit selected2772 0 32 4 123870566570 6271405941 (by decide) paid2772_32 chunk2772_32

private theorem chunk2772_36 : ((List.range' 36 4).map selected2772).sum=4891437310 := by
  decide +kernel

private theorem paid2772_40 : (∑ i∈Ico 0 40,selected2772 i)=135033409821 :=
  @append_credit selected2772 0 36 4 130141972511 4891437310 (by decide) paid2772_36 chunk2772_36

private theorem chunk2772_40 : ((List.range' 40 4).map selected2772).sum=3693114938 := by
  decide +kernel

private theorem paid2772_44 : (∑ i∈Ico 0 44,selected2772 i)=138726524759 :=
  @append_credit selected2772 0 40 4 135033409821 3693114938 (by decide) paid2772_40 chunk2772_40

private theorem chunk2772_44 : ((List.range' 44 4).map selected2772).sum=2671183903 := by
  decide +kernel

private theorem paid2772_48 : (∑ i∈Ico 0 48,selected2772 i)=141397708662 :=
  @append_credit selected2772 0 44 4 138726524759 2671183903 (by decide) paid2772_44 chunk2772_44

private theorem chunk2772_48 : ((List.range' 48 4).map selected2772).sum=1820785041 := by
  decide +kernel

private theorem paid2772_52 : (∑ i∈Ico 0 52,selected2772 i)=143218493703 :=
  @append_credit selected2772 0 48 4 141397708662 1820785041 (by decide) paid2772_48 chunk2772_48

private theorem chunk2772_52 : ((List.range' 52 4).map selected2772).sum=1137628127 := by
  decide +kernel

private theorem paid2772_56 : (∑ i∈Ico 0 56,selected2772 i)=144356121830 :=
  @append_credit selected2772 0 52 4 143218493703 1137628127 (by decide) paid2772_52 chunk2772_52

private theorem chunk2772_56 : ((List.range' 56 4).map selected2772).sum=617939417 := by
  decide +kernel

private theorem paid2772_60 : (∑ i∈Ico 0 60,selected2772 i)=144974061247 :=
  @append_credit selected2772 0 56 4 144356121830 617939417 (by decide) paid2772_56 chunk2772_56

private theorem chunk2772_60 : ((List.range' 60 4).map selected2772).sum=258396880 := by
  decide +kernel

private theorem paid2772_64 : (∑ i∈Ico 0 64,selected2772 i)=145232458127 :=
  @append_credit selected2772 0 60 4 144974061247 258396880 (by decide) paid2772_60 chunk2772_60

private theorem chunk2772_64 : ((List.range' 64 4).map selected2772).sum=56156713 := by
  decide +kernel

private theorem paid2772_68 : (∑ i∈Ico 0 68,selected2772 i)=145288614840 :=
  @append_credit selected2772 0 64 4 145232458127 56156713 (by decide) paid2772_64 chunk2772_64

private theorem chunk2772_68 : ((List.range' 68 4).map selected2772).sum=641104 := by
  decide +kernel

private theorem paid2772_72 : (∑ i∈Ico 0 72,selected2772 i)=145289255944 :=
  @append_credit selected2772 0 68 4 145288614840 641104 (by decide) paid2772_68 chunk2772_68

private theorem chunk2772_72 : ((List.range' 72 4).map selected2772).sum=0 := by
  decide +kernel

private theorem paid2772_76 : (∑ i∈Ico 0 76,selected2772 i)=145289255944 :=
  @append_credit selected2772 0 72 4 145289255944 0 (by decide) paid2772_72 chunk2772_72

private theorem chunk2772_76 : ((List.range' 76 4).map selected2772).sum=0 := by
  decide +kernel

private theorem paid2772_80 : (∑ i∈Ico 0 80,selected2772 i)=145289255944 :=
  @append_credit selected2772 0 76 4 145289255944 0 (by decide) paid2772_76 chunk2772_76

private theorem chunk2772_80 : ((List.range' 80 4).map selected2772).sum=0 := by
  decide +kernel

private theorem paid2772_84 : (∑ i∈Ico 0 84,selected2772 i)=145289255944 :=
  @append_credit selected2772 0 80 4 145289255944 0 (by decide) paid2772_80 chunk2772_80

private theorem chunk2772_84 : ((List.range' 84 4).map selected2772).sum=0 := by
  decide +kernel

private theorem paid2772_88 : (∑ i∈Ico 0 88,selected2772 i)=145289255944 :=
  @append_credit selected2772 0 84 4 145289255944 0 (by decide) paid2772_84 chunk2772_84

private theorem chunk2772_88 : ((List.range' 88 4).map selected2772).sum=0 := by
  decide +kernel

private theorem paid2772_92 : (∑ i∈Ico 0 92,selected2772 i)=145289255944 :=
  @append_credit selected2772 0 88 4 145289255944 0 (by decide) paid2772_88 chunk2772_88

private theorem chunk2772_92 : ((List.range' 92 4).map selected2772).sum=0 := by
  decide +kernel

private theorem paid2772_96 : (∑ i∈Ico 0 96,selected2772 i)=145289255944 :=
  @append_credit selected2772 0 92 4 145289255944 0 (by decide) paid2772_92 chunk2772_92

private theorem chunk2772_96 : ((List.range' 96 4).map selected2772).sum=0 := by
  decide +kernel

private theorem paid2772_100 : (∑ i∈Ico 0 100,selected2772 i)=145289255944 :=
  @append_credit selected2772 0 96 4 145289255944 0 (by decide) paid2772_96 chunk2772_96

private theorem chunk2772_100 : ((List.range' 100 2).map selected2772).sum=0 := by
  decide +kernel

private theorem paid2772_102 : (∑ i∈Ico 0 102,selected2772 i)=145289255944 :=
  @append_credit selected2772 0 100 2 145289255944 0 (by decide) paid2772_100 chunk2772_100

theorem refund2772 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2772≤((n+1)^2-1)^4) (higher : 2773≤J) :
    (145289255944:ℝ)*1364*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1364 m :=
  @refund_from_read n A 2772 2773 J 1364 829 145289255944 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2772 2773 1364 829 prefix2772
      change (∑ i∈Ico 0 102,selected2772 i) ≤ _ at bound
      rwa [paid2772_102] at bound)

#print axioms refund2772

private def prefix2792 (i : ℕ) : ℕ := #[286, 282, 278, 274, 270, 266, 262, 258, 254, 250, 246, 242, 238, 234, 230, 226, 222, 218, 214, 210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 114, 110, 106, 102, 98, 94, 90, 86, 82, 78, 74, 70, 66, 62, 57, 53, 49, 45, 41, 37, 33, 29, 25, 21, 17, 13, 9, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2792 (i : ℕ) : ℕ := rowCredit 2792 2793 1364 (min 839 (prefix2792 i)) i

private theorem chunk2792_0 : ((List.range' 0 4).map selected2792).sum=26493240829 := by
  decide +kernel

private theorem paid2792_4 : (∑ i∈Ico 0 4,selected2792 i)=26493240829 :=
  @append_credit selected2792 0 0 4 0 26493240829 (by decide) (by simp only [Ico_self,sum_empty]) chunk2792_0

private theorem chunk2792_4 : ((List.range' 4 4).map selected2792).sum=23271657811 := by
  decide +kernel

private theorem paid2792_8 : (∑ i∈Ico 0 8,selected2792 i)=49764898640 :=
  @append_credit selected2792 0 4 4 26493240829 23271657811 (by decide) paid2792_4 chunk2792_4

private theorem chunk2792_8 : ((List.range' 8 4).map selected2792).sum=20300393803 := by
  decide +kernel

private theorem paid2792_12 : (∑ i∈Ico 0 12,selected2792 i)=70065292443 :=
  @append_credit selected2792 0 8 4 49764898640 20300393803 (by decide) paid2792_8 chunk2792_8

private theorem chunk2792_12 : ((List.range' 12 4).map selected2792).sum=17567658986 := by
  decide +kernel

private theorem paid2792_16 : (∑ i∈Ico 0 16,selected2792 i)=87632951429 :=
  @append_credit selected2792 0 12 4 70065292443 17567658986 (by decide) paid2792_12 chunk2792_12

private theorem chunk2792_16 : ((List.range' 16 4).map selected2792).sum=15064226990 := by
  decide +kernel

private theorem paid2792_20 : (∑ i∈Ico 0 20,selected2792 i)=102697178419 :=
  @append_credit selected2792 0 16 4 87632951429 15064226990 (by decide) paid2792_16 chunk2792_16

private theorem chunk2792_20 : ((List.range' 20 4).map selected2792).sum=12781020862 := by
  decide +kernel

private theorem paid2792_24 : (∑ i∈Ico 0 24,selected2792 i)=115478199281 :=
  @append_credit selected2792 0 20 4 102697178419 12781020862 (by decide) paid2792_20 chunk2792_20

private theorem chunk2792_24 : ((List.range' 24 4).map selected2792).sum=10708737898 := by
  decide +kernel

private theorem paid2792_28 : (∑ i∈Ico 0 28,selected2792 i)=126186937179 :=
  @append_credit selected2792 0 24 4 115478199281 10708737898 (by decide) paid2792_24 chunk2792_24

private theorem chunk2792_28 : ((List.range' 28 4).map selected2792).sum=8839920934 := by
  decide +kernel

private theorem paid2792_32 : (∑ i∈Ico 0 32,selected2792 i)=135026858113 :=
  @append_credit selected2792 0 28 4 126186937179 8839920934 (by decide) paid2792_28 chunk2792_28

private theorem chunk2792_32 : ((List.range' 32 4).map selected2792).sum=7167397161 := by
  decide +kernel

private theorem paid2792_36 : (∑ i∈Ico 0 36,selected2792 i)=142194255274 :=
  @append_credit selected2792 0 32 4 135026858113 7167397161 (by decide) paid2792_32 chunk2792_32

private theorem chunk2792_36 : ((List.range' 36 4).map selected2792).sum=5684221130 := by
  decide +kernel

private theorem paid2792_40 : (∑ i∈Ico 0 40,selected2792 i)=147878476404 :=
  @append_credit selected2792 0 36 4 142194255274 5684221130 (by decide) paid2792_36 chunk2792_36

private theorem chunk2792_40 : ((List.range' 40 4).map selected2792).sum=4384390660 := by
  decide +kernel

private theorem paid2792_44 : (∑ i∈Ico 0 44,selected2792 i)=152262867064 :=
  @append_credit selected2792 0 40 4 147878476404 4384390660 (by decide) paid2792_40 chunk2792_40

private theorem chunk2792_44 : ((List.range' 44 4).map selected2792).sum=3262462550 := by
  decide +kernel

private theorem paid2792_48 : (∑ i∈Ico 0 48,selected2792 i)=155525329614 :=
  @append_credit selected2792 0 44 4 152262867064 3262462550 (by decide) paid2792_44 chunk2792_44

private theorem chunk2792_48 : ((List.range' 48 4).map selected2792).sum=2313366051 := by
  decide +kernel

private theorem paid2792_52 : (∑ i∈Ico 0 52,selected2792 i)=157838695665 :=
  @append_credit selected2792 0 48 4 155525329614 2313366051 (by decide) paid2792_48 chunk2792_48

private theorem chunk2792_52 : ((List.range' 52 4).map selected2792).sum=1532604910 := by
  decide +kernel

private theorem paid2792_56 : (∑ i∈Ico 0 56,selected2792 i)=159371300575 :=
  @append_credit selected2792 0 52 4 157838695665 1532604910 (by decide) paid2792_52 chunk2792_52

private theorem chunk2792_56 : ((List.range' 56 4).map selected2792).sum=916204502 := by
  decide +kernel

private theorem paid2792_60 : (∑ i∈Ico 0 60,selected2792 i)=160287505077 :=
  @append_credit selected2792 0 56 4 159371300575 916204502 (by decide) paid2792_56 chunk2792_56

private theorem chunk2792_60 : ((List.range' 60 4).map selected2792).sum=460625398 := by
  decide +kernel

private theorem paid2792_64 : (∑ i∈Ico 0 64,selected2792 i)=160748130475 :=
  @append_credit selected2792 0 60 4 160287505077 460625398 (by decide) paid2792_60 chunk2792_60

private theorem chunk2792_64 : ((List.range' 64 4).map selected2792).sum=162805963 := by
  decide +kernel

private theorem paid2792_68 : (∑ i∈Ico 0 68,selected2792 i)=160910936438 :=
  @append_credit selected2792 0 64 4 160748130475 162805963 (by decide) paid2792_64 chunk2792_64

private theorem chunk2792_68 : ((List.range' 68 4).map selected2792).sum=20154377 := by
  decide +kernel

private theorem paid2792_72 : (∑ i∈Ico 0 72,selected2792 i)=160931090815 :=
  @append_credit selected2792 0 68 4 160910936438 20154377 (by decide) paid2792_68 chunk2792_68

private theorem chunk2792_72 : ((List.range' 72 4).map selected2792).sum=0 := by
  decide +kernel

private theorem paid2792_76 : (∑ i∈Ico 0 76,selected2792 i)=160931090815 :=
  @append_credit selected2792 0 72 4 160931090815 0 (by decide) paid2792_72 chunk2792_72

private theorem chunk2792_76 : ((List.range' 76 4).map selected2792).sum=0 := by
  decide +kernel

private theorem paid2792_80 : (∑ i∈Ico 0 80,selected2792 i)=160931090815 :=
  @append_credit selected2792 0 76 4 160931090815 0 (by decide) paid2792_76 chunk2792_76

private theorem chunk2792_80 : ((List.range' 80 4).map selected2792).sum=0 := by
  decide +kernel

private theorem paid2792_84 : (∑ i∈Ico 0 84,selected2792 i)=160931090815 :=
  @append_credit selected2792 0 80 4 160931090815 0 (by decide) paid2792_80 chunk2792_80

private theorem chunk2792_84 : ((List.range' 84 4).map selected2792).sum=0 := by
  decide +kernel

private theorem paid2792_88 : (∑ i∈Ico 0 88,selected2792 i)=160931090815 :=
  @append_credit selected2792 0 84 4 160931090815 0 (by decide) paid2792_84 chunk2792_84

private theorem chunk2792_88 : ((List.range' 88 4).map selected2792).sum=0 := by
  decide +kernel

private theorem paid2792_92 : (∑ i∈Ico 0 92,selected2792 i)=160931090815 :=
  @append_credit selected2792 0 88 4 160931090815 0 (by decide) paid2792_88 chunk2792_88

private theorem chunk2792_92 : ((List.range' 92 4).map selected2792).sum=0 := by
  decide +kernel

private theorem paid2792_96 : (∑ i∈Ico 0 96,selected2792 i)=160931090815 :=
  @append_credit selected2792 0 92 4 160931090815 0 (by decide) paid2792_92 chunk2792_92

private theorem chunk2792_96 : ((List.range' 96 4).map selected2792).sum=0 := by
  decide +kernel

private theorem paid2792_100 : (∑ i∈Ico 0 100,selected2792 i)=160931090815 :=
  @append_credit selected2792 0 96 4 160931090815 0 (by decide) paid2792_96 chunk2792_96

private theorem chunk2792_100 : ((List.range' 100 2).map selected2792).sum=0 := by
  decide +kernel

private theorem paid2792_102 : (∑ i∈Ico 0 102,selected2792 i)=160931090815 :=
  @append_credit selected2792 0 100 2 160931090815 0 (by decide) paid2792_100 chunk2792_100

theorem refund2792 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2792≤((n+1)^2-1)^4) (higher : 2793≤J) :
    (160931090815:ℝ)*1364*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1364 m :=
  @refund_from_read n A 2792 2793 J 1364 839 160931090815 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2792 2793 1364 839 prefix2792
      change (∑ i∈Ico 0 102,selected2792 i) ≤ _ at bound
      rwa [paid2792_102] at bound)

#print axioms refund2792

end OppermannP2.D9Terminal.H693
