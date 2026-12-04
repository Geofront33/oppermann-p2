import OppermannP2.Analytic.D9UnitPairs282

/-! Unit-score refunded mass from the shared Z282 bank. -/

namespace OppermannP2.D9Terminal.H722

open Finset SievePointwise FineD9
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)
open UnitPairs282

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2888 (i : ℕ) : ℕ := #[334, 330, 326, 322, 318, 314, 310, 306, 302, 298, 294, 290, 286, 282, 278, 274, 270, 266, 262, 258, 254, 250, 246, 242, 238, 234, 230, 226, 222, 218, 214, 210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 114, 110, 105, 101, 97, 93, 89, 85, 81, 77, 73, 69, 65, 61, 57, 53, 49, 45, 41, 37, 33, 29, 25, 21, 17, 13, 9, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2888 (i : ℕ) : ℕ := rowCredit 2888 2889 1422 (min 887 (prefix2888 i)) i

private theorem chunk2888_0 : ((List.range' 0 4).map selected2888).sum=32075336751 := by
  decide +kernel

private theorem paid2888_4 : (∑ i∈Ico 0 4,selected2888 i)=32075336751 :=
  @append_credit selected2888 0 0 4 0 32075336751 (by decide) (by simp only [Ico_self,sum_empty]) chunk2888_0

private theorem chunk2888_4 : ((List.range' 4 4).map selected2888).sum=28658746041 := by
  decide +kernel

private theorem paid2888_8 : (∑ i∈Ico 0 8,selected2888 i)=60734082792 :=
  @append_credit selected2888 0 4 4 32075336751 28658746041 (by decide) paid2888_4 chunk2888_4

private theorem chunk2888_8 : ((List.range' 8 4).map selected2888).sum=25482131035 := by
  decide +kernel

private theorem paid2888_12 : (∑ i∈Ico 0 12,selected2888 i)=86216213827 :=
  @append_credit selected2888 0 8 4 60734082792 25482131035 (by decide) paid2888_8 chunk2888_8

private theorem chunk2888_12 : ((List.range' 12 4).map selected2888).sum=22533478981 := by
  decide +kernel

private theorem paid2888_16 : (∑ i∈Ico 0 16,selected2888 i)=108749692808 :=
  @append_credit selected2888 0 12 4 86216213827 22533478981 (by decide) paid2888_12 chunk2888_12

private theorem chunk2888_16 : ((List.range' 16 4).map selected2888).sum=19803730260 := by
  decide +kernel

private theorem paid2888_20 : (∑ i∈Ico 0 20,selected2888 i)=128553423068 :=
  @append_credit selected2888 0 16 4 108749692808 19803730260 (by decide) paid2888_16 chunk2888_16

private theorem chunk2888_20 : ((List.range' 20 4).map selected2888).sum=17283842466 := by
  decide +kernel

private theorem paid2888_24 : (∑ i∈Ico 0 24,selected2888 i)=145837265534 :=
  @append_credit selected2888 0 20 4 128553423068 17283842466 (by decide) paid2888_20 chunk2888_20

private theorem chunk2888_24 : ((List.range' 24 4).map selected2888).sum=14964165421 := by
  decide +kernel

private theorem paid2888_28 : (∑ i∈Ico 0 28,selected2888 i)=160801430955 :=
  @append_credit selected2888 0 24 4 145837265534 14964165421 (by decide) paid2888_24 chunk2888_24

private theorem chunk2888_28 : ((List.range' 28 4).map selected2888).sum=12837234438 := by
  decide +kernel

private theorem paid2888_32 : (∑ i∈Ico 0 32,selected2888 i)=173638665393 :=
  @append_credit selected2888 0 28 4 160801430955 12837234438 (by decide) paid2888_28 chunk2888_28

private theorem chunk2888_32 : ((List.range' 32 4).map selected2888).sum=10895755371 := by
  decide +kernel

private theorem paid2888_36 : (∑ i∈Ico 0 36,selected2888 i)=184534420764 :=
  @append_credit selected2888 0 32 4 173638665393 10895755371 (by decide) paid2888_32 chunk2888_32

private theorem chunk2888_36 : ((List.range' 36 4).map selected2888).sum=9132417594 := by
  decide +kernel

private theorem paid2888_40 : (∑ i∈Ico 0 40,selected2888 i)=193666838358 :=
  @append_credit selected2888 0 36 4 184534420764 9132417594 (by decide) paid2888_36 chunk2888_36

private theorem chunk2888_40 : ((List.range' 40 4).map selected2888).sum=7540963767 := by
  decide +kernel

private theorem paid2888_44 : (∑ i∈Ico 0 44,selected2888 i)=201207802125 :=
  @append_credit selected2888 0 40 4 193666838358 7540963767 (by decide) paid2888_40 chunk2888_40

private theorem chunk2888_44 : ((List.range' 44 4).map selected2888).sum=6115688375 := by
  decide +kernel

private theorem paid2888_48 : (∑ i∈Ico 0 48,selected2888 i)=207323490500 :=
  @append_credit selected2888 0 44 4 201207802125 6115688375 (by decide) paid2888_44 chunk2888_44

private theorem chunk2888_48 : ((List.range' 48 4).map selected2888).sum=4851108029 := by
  decide +kernel

private theorem paid2888_52 : (∑ i∈Ico 0 52,selected2888 i)=212174598529 :=
  @append_credit selected2888 0 48 4 207323490500 4851108029 (by decide) paid2888_48 chunk2888_48

private theorem chunk2888_52 : ((List.range' 52 4).map selected2888).sum=3742288139 := by
  decide +kernel

private theorem paid2888_56 : (∑ i∈Ico 0 56,selected2888 i)=215916886668 :=
  @append_credit selected2888 0 52 4 212174598529 3742288139 (by decide) paid2888_52 chunk2888_52

private theorem chunk2888_56 : ((List.range' 56 4).map selected2888).sum=2784806765 := by
  decide +kernel

private theorem paid2888_60 : (∑ i∈Ico 0 60,selected2888 i)=218701693433 :=
  @append_credit selected2888 0 56 4 215916886668 2784806765 (by decide) paid2888_56 chunk2888_56

private theorem chunk2888_60 : ((List.range' 60 4).map selected2888).sum=1974554210 := by
  decide +kernel

private theorem paid2888_64 : (∑ i∈Ico 0 64,selected2888 i)=220676247643 :=
  @append_credit selected2888 0 60 4 218701693433 1974554210 (by decide) paid2888_60 chunk2888_60

private theorem chunk2888_64 : ((List.range' 64 4).map selected2888).sum=1307863576 := by
  decide +kernel

private theorem paid2888_68 : (∑ i∈Ico 0 68,selected2888 i)=221984111219 :=
  @append_credit selected2888 0 64 4 220676247643 1307863576 (by decide) paid2888_64 chunk2888_64

private theorem chunk2888_68 : ((List.range' 68 4).map selected2888).sum=781457216 := by
  decide +kernel

private theorem paid2888_72 : (∑ i∈Ico 0 72,selected2888 i)=222765568435 :=
  @append_credit selected2888 0 68 4 221984111219 781457216 (by decide) paid2888_68 chunk2888_68

private theorem chunk2888_72 : ((List.range' 72 4).map selected2888).sum=392456597 := by
  decide +kernel

private theorem paid2888_76 : (∑ i∈Ico 0 76,selected2888 i)=223158025032 :=
  @append_credit selected2888 0 72 4 222765568435 392456597 (by decide) paid2888_72 chunk2888_72

private theorem chunk2888_76 : ((List.range' 76 4).map selected2888).sum=138335691 := by
  decide +kernel

private theorem paid2888_80 : (∑ i∈Ico 0 80,selected2888 i)=223296360723 :=
  @append_credit selected2888 0 76 4 223158025032 138335691 (by decide) paid2888_76 chunk2888_76

private theorem chunk2888_80 : ((List.range' 80 4).map selected2888).sum=16962391 := by
  decide +kernel

private theorem paid2888_84 : (∑ i∈Ico 0 84,selected2888 i)=223313323114 :=
  @append_credit selected2888 0 80 4 223296360723 16962391 (by decide) paid2888_80 chunk2888_80

private theorem chunk2888_84 : ((List.range' 84 4).map selected2888).sum=0 := by
  decide +kernel

private theorem paid2888_88 : (∑ i∈Ico 0 88,selected2888 i)=223313323114 :=
  @append_credit selected2888 0 84 4 223313323114 0 (by decide) paid2888_84 chunk2888_84

private theorem chunk2888_88 : ((List.range' 88 4).map selected2888).sum=0 := by
  decide +kernel

private theorem paid2888_92 : (∑ i∈Ico 0 92,selected2888 i)=223313323114 :=
  @append_credit selected2888 0 88 4 223313323114 0 (by decide) paid2888_88 chunk2888_88

private theorem chunk2888_92 : ((List.range' 92 4).map selected2888).sum=0 := by
  decide +kernel

private theorem paid2888_96 : (∑ i∈Ico 0 96,selected2888 i)=223313323114 :=
  @append_credit selected2888 0 92 4 223313323114 0 (by decide) paid2888_92 chunk2888_92

private theorem chunk2888_96 : ((List.range' 96 4).map selected2888).sum=0 := by
  decide +kernel

private theorem paid2888_100 : (∑ i∈Ico 0 100,selected2888 i)=223313323114 :=
  @append_credit selected2888 0 96 4 223313323114 0 (by decide) paid2888_96 chunk2888_96

private theorem chunk2888_100 : ((List.range' 100 2).map selected2888).sum=0 := by
  decide +kernel

private theorem paid2888_102 : (∑ i∈Ico 0 102,selected2888 i)=223313323114 :=
  @append_credit selected2888 0 100 2 223313323114 0 (by decide) paid2888_100 chunk2888_100

theorem refund2888 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2888≤((n+1)^2-1)^4) (higher : 2889≤J) :
    (223313323114:ℝ)*1422*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1422 m :=
  @refund_from_read n A 2888 2889 J 1422 887 223313323114 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2888 2889 1422 887 prefix2888
      change (∑ i∈Ico 0 102,selected2888 i) ≤ _ at bound
      rwa [paid2888_102] at bound)

#print axioms refund2888

private def prefix2908 (i : ℕ) : ℕ := #[344, 340, 336, 332, 328, 324, 320, 316, 312, 308, 304, 300, 296, 292, 288, 284, 280, 276, 272, 268, 264, 260, 256, 252, 248, 244, 240, 236, 232, 228, 224, 220, 216, 212, 208, 204, 200, 196, 192, 188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 124, 120, 115, 111, 107, 103, 99, 95, 91, 87, 83, 79, 75, 71, 67, 63, 59, 55, 51, 47, 43, 39, 35, 31, 27, 23, 19, 15, 11, 7, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2908 (i : ℕ) : ℕ := rowCredit 2908 2909 1422 (min 897 (prefix2908 i)) i

private theorem chunk2908_0 : ((List.range' 0 4).map selected2908).sum=34002216160 := by
  decide +kernel

private theorem paid2908_4 : (∑ i∈Ico 0 4,selected2908 i)=34002216160 :=
  @append_credit selected2908 0 0 4 0 34002216160 (by decide) (by simp only [Ico_self,sum_empty]) chunk2908_0

private theorem chunk2908_4 : ((List.range' 4 4).map selected2908).sum=30470383099 := by
  decide +kernel

private theorem paid2908_8 : (∑ i∈Ico 0 8,selected2908 i)=64472599259 :=
  @append_credit selected2908 0 4 4 34002216160 30470383099 (by decide) paid2908_4 chunk2908_4

private theorem chunk2908_8 : ((List.range' 8 4).map selected2908).sum=27181965623 := by
  decide +kernel

private theorem paid2908_12 : (∑ i∈Ico 0 12,selected2908 i)=91654564882 :=
  @append_credit selected2908 0 8 4 64472599259 27181965623 (by decide) paid2908_8 chunk2908_8

private theorem chunk2908_12 : ((List.range' 12 4).map selected2908).sum=24124659588 := by
  decide +kernel

private theorem paid2908_16 : (∑ i∈Ico 0 16,selected2908 i)=115779224470 :=
  @append_credit selected2908 0 12 4 91654564882 24124659588 (by decide) paid2908_12 chunk2908_12

private theorem chunk2908_16 : ((List.range' 16 4).map selected2908).sum=21289265800 := by
  decide +kernel

private theorem paid2908_20 : (∑ i∈Ico 0 20,selected2908 i)=137068490270 :=
  @append_credit selected2908 0 16 4 115779224470 21289265800 (by decide) paid2908_16 chunk2908_16

private theorem chunk2908_20 : ((List.range' 20 4).map selected2908).sum=18666575389 := by
  decide +kernel

private theorem paid2908_24 : (∑ i∈Ico 0 24,selected2908 i)=155735065659 :=
  @append_credit selected2908 0 20 4 137068490270 18666575389 (by decide) paid2908_20 chunk2908_20

private theorem chunk2908_24 : ((List.range' 24 4).map selected2908).sum=16246674996 := by
  decide +kernel

private theorem paid2908_28 : (∑ i∈Ico 0 28,selected2908 i)=171981740655 :=
  @append_credit selected2908 0 24 4 155735065659 16246674996 (by decide) paid2908_24 chunk2908_24

private theorem chunk2908_28 : ((List.range' 28 4).map selected2908).sum=14021962173 := by
  decide +kernel

private theorem paid2908_32 : (∑ i∈Ico 0 32,selected2908 i)=186003702828 :=
  @append_credit selected2908 0 28 4 171981740655 14021962173 (by decide) paid2908_28 chunk2908_28

private theorem chunk2908_32 : ((List.range' 32 4).map selected2908).sum=11984986092 := by
  decide +kernel

private theorem paid2908_36 : (∑ i∈Ico 0 36,selected2908 i)=197988688920 :=
  @append_credit selected2908 0 32 4 186003702828 11984986092 (by decide) paid2908_32 chunk2908_32

private theorem chunk2908_36 : ((List.range' 36 4).map selected2908).sum=10128226188 := by
  decide +kernel

private theorem paid2908_40 : (∑ i∈Ico 0 40,selected2908 i)=208116915108 :=
  @append_credit selected2908 0 36 4 197988688920 10128226188 (by decide) paid2908_36 chunk2908_36

private theorem chunk2908_40 : ((List.range' 40 4).map selected2908).sum=8445265578 := by
  decide +kernel

private theorem paid2908_44 : (∑ i∈Ico 0 44,selected2908 i)=216562180686 :=
  @append_credit selected2908 0 40 4 208116915108 8445265578 (by decide) paid2908_40 chunk2908_40

private theorem chunk2908_44 : ((List.range' 44 4).map selected2908).sum=6930253162 := by
  decide +kernel

private theorem paid2908_48 : (∑ i∈Ico 0 48,selected2908 i)=223492433848 :=
  @append_credit selected2908 0 44 4 216562180686 6930253162 (by decide) paid2908_44 chunk2908_44

private theorem chunk2908_48 : ((List.range' 48 4).map selected2908).sum=5577533814 := by
  decide +kernel

private theorem paid2908_52 : (∑ i∈Ico 0 52,selected2908 i)=229069967662 :=
  @append_credit selected2908 0 48 4 223492433848 5577533814 (by decide) paid2908_48 chunk2908_48

private theorem chunk2908_52 : ((List.range' 52 4).map selected2908).sum=4382010454 := by
  decide +kernel

private theorem paid2908_56 : (∑ i∈Ico 0 56,selected2908 i)=233451978116 :=
  @append_credit selected2908 0 52 4 229069967662 4382010454 (by decide) paid2908_52 chunk2908_52

private theorem chunk2908_56 : ((List.range' 56 4).map selected2908).sum=3339113392 := by
  decide +kernel

private theorem paid2908_60 : (∑ i∈Ico 0 60,selected2908 i)=236791091508 :=
  @append_credit selected2908 0 56 4 233451978116 3339113392 (by decide) paid2908_56 chunk2908_56

private theorem chunk2908_60 : ((List.range' 60 4).map selected2908).sum=2444567410 := by
  decide +kernel

private theorem paid2908_64 : (∑ i∈Ico 0 64,selected2908 i)=239235658918 :=
  @append_credit selected2908 0 60 4 236791091508 2444567410 (by decide) paid2908_60 chunk2908_60

private theorem chunk2908_64 : ((List.range' 64 4).map selected2908).sum=1694546908 := by
  decide +kernel

private theorem paid2908_68 : (∑ i∈Ico 0 68,selected2908 i)=240930205826 :=
  @append_credit selected2908 0 64 4 239235658918 1694546908 (by decide) paid2908_64 chunk2908_64

private theorem chunk2908_68 : ((List.range' 68 4).map selected2908).sum=1085610990 := by
  decide +kernel

private theorem paid2908_72 : (∑ i∈Ico 0 72,selected2908 i)=242015816816 :=
  @append_credit selected2908 0 68 4 240930205826 1085610990 (by decide) paid2908_68 chunk2908_68

private theorem chunk2908_72 : ((List.range' 72 4).map selected2908).sum=614721049 := by
  decide +kernel

private theorem paid2908_76 : (∑ i∈Ico 0 76,selected2908 i)=242630537865 :=
  @append_credit selected2908 0 72 4 242015816816 614721049 (by decide) paid2908_72 chunk2908_72

private theorem chunk2908_76 : ((List.range' 76 4).map selected2908).sum=279175850 := by
  decide +kernel

private theorem paid2908_80 : (∑ i∈Ico 0 80,selected2908 i)=242909713715 :=
  @append_credit selected2908 0 76 4 242630537865 279175850 (by decide) paid2908_76 chunk2908_76

private theorem chunk2908_80 : ((List.range' 80 4).map selected2908).sum=76672804 := by
  decide +kernel

private theorem paid2908_84 : (∑ i∈Ico 0 84,selected2908 i)=242986386519 :=
  @append_credit selected2908 0 80 4 242909713715 76672804 (by decide) paid2908_80 chunk2908_80

private theorem chunk2908_84 : ((List.range' 84 4).map selected2908).sum=3428592 := by
  decide +kernel

private theorem paid2908_88 : (∑ i∈Ico 0 88,selected2908 i)=242989815111 :=
  @append_credit selected2908 0 84 4 242986386519 3428592 (by decide) paid2908_84 chunk2908_84

private theorem chunk2908_88 : ((List.range' 88 4).map selected2908).sum=0 := by
  decide +kernel

private theorem paid2908_92 : (∑ i∈Ico 0 92,selected2908 i)=242989815111 :=
  @append_credit selected2908 0 88 4 242989815111 0 (by decide) paid2908_88 chunk2908_88

private theorem chunk2908_92 : ((List.range' 92 4).map selected2908).sum=0 := by
  decide +kernel

private theorem paid2908_96 : (∑ i∈Ico 0 96,selected2908 i)=242989815111 :=
  @append_credit selected2908 0 92 4 242989815111 0 (by decide) paid2908_92 chunk2908_92

private theorem chunk2908_96 : ((List.range' 96 4).map selected2908).sum=0 := by
  decide +kernel

private theorem paid2908_100 : (∑ i∈Ico 0 100,selected2908 i)=242989815111 :=
  @append_credit selected2908 0 96 4 242989815111 0 (by decide) paid2908_96 chunk2908_96

private theorem chunk2908_100 : ((List.range' 100 2).map selected2908).sum=0 := by
  decide +kernel

private theorem paid2908_102 : (∑ i∈Ico 0 102,selected2908 i)=242989815111 :=
  @append_credit selected2908 0 100 2 242989815111 0 (by decide) paid2908_100 chunk2908_100

theorem refund2908 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2908≤((n+1)^2-1)^4) (higher : 2909≤J) :
    (242989815111:ℝ)*1422*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1422 m :=
  @refund_from_read n A 2908 2909 J 1422 897 242989815111 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2908 2909 1422 897 prefix2908
      change (∑ i∈Ico 0 102,selected2908 i) ≤ _ at bound
      rwa [paid2908_102] at bound)

#print axioms refund2908

end OppermannP2.D9Terminal.H722
