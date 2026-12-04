import OppermannP2.Analytic.D9UnitPairs282

/-! Unit-score refunded mass from the shared Z282 bank. -/

namespace OppermannP2.D9Terminal.H656

open Finset SievePointwise FineD9
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)
open UnitPairs282

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2626 (i : ℕ) : ℕ := #[203, 199, 195, 191, 187, 183, 179, 175, 171, 167, 163, 159, 155, 151, 147, 143, 139, 135, 131, 127, 123, 119, 115, 111, 107, 103, 99, 95, 91, 87, 83, 79, 75, 71, 67, 63, 59, 55, 51, 47, 43, 39, 35, 31, 27, 23, 19, 15, 11, 7, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2626 (i : ℕ) : ℕ := rowCredit 2626 2627 1284 (min 756 (prefix2626 i)) i

private theorem chunk2626_0 : ((List.range' 0 4).map selected2626).sum=15840805639 := by
  decide +kernel

private theorem paid2626_4 : (∑ i∈Ico 0 4,selected2626 i)=15840805639 :=
  @append_credit selected2626 0 0 4 0 15840805639 (by decide) (by simp only [Ico_self,sum_empty]) chunk2626_0

private theorem chunk2626_4 : ((List.range' 4 4).map selected2626).sum=13227908711 := by
  decide +kernel

private theorem paid2626_8 : (∑ i∈Ico 0 8,selected2626 i)=29068714350 :=
  @append_credit selected2626 0 4 4 15840805639 13227908711 (by decide) paid2626_4 chunk2626_4

private theorem chunk2626_8 : ((List.range' 8 4).map selected2626).sum=10878232426 := by
  decide +kernel

private theorem paid2626_12 : (∑ i∈Ico 0 12,selected2626 i)=39946946776 :=
  @append_credit selected2626 0 8 4 29068714350 10878232426 (by decide) paid2626_8 chunk2626_8

private theorem chunk2626_12 : ((List.range' 12 4).map selected2626).sum=8781099468 := by
  decide +kernel

private theorem paid2626_16 : (∑ i∈Ico 0 16,selected2626 i)=48728046244 :=
  @append_credit selected2626 0 12 4 39946946776 8781099468 (by decide) paid2626_12 chunk2626_12

private theorem chunk2626_16 : ((List.range' 16 4).map selected2626).sum=6927673721 := by
  decide +kernel

private theorem paid2626_20 : (∑ i∈Ico 0 20,selected2626 i)=55655719965 :=
  @append_credit selected2626 0 16 4 48728046244 6927673721 (by decide) paid2626_16 chunk2626_16

private theorem chunk2626_20 : ((List.range' 20 4).map selected2626).sum=5309545012 := by
  decide +kernel

private theorem paid2626_24 : (∑ i∈Ico 0 24,selected2626 i)=60965264977 :=
  @append_credit selected2626 0 20 4 55655719965 5309545012 (by decide) paid2626_20 chunk2626_20

private theorem chunk2626_24 : ((List.range' 24 4).map selected2626).sum=3918722728 := by
  decide +kernel

private theorem paid2626_28 : (∑ i∈Ico 0 28,selected2626 i)=64883987705 :=
  @append_credit selected2626 0 24 4 60965264977 3918722728 (by decide) paid2626_24 chunk2626_24

private theorem chunk2626_28 : ((List.range' 28 4).map selected2626).sum=2748497882 := by
  decide +kernel

private theorem paid2626_32 : (∑ i∈Ico 0 32,selected2626 i)=67632485587 :=
  @append_credit selected2626 0 28 4 64883987705 2748497882 (by decide) paid2626_28 chunk2626_28

private theorem chunk2626_32 : ((List.range' 32 4).map selected2626).sum=1792690574 := by
  decide +kernel

private theorem paid2626_36 : (∑ i∈Ico 0 36,selected2626 i)=69425176161 :=
  @append_credit selected2626 0 32 4 67632485587 1792690574 (by decide) paid2626_32 chunk2626_32

private theorem chunk2626_36 : ((List.range' 36 4).map selected2626).sum=1045741712 := by
  decide +kernel

private theorem paid2626_40 : (∑ i∈Ico 0 40,selected2626 i)=70470917873 :=
  @append_credit selected2626 0 36 4 69425176161 1045741712 (by decide) paid2626_36 chunk2626_36

private theorem chunk2626_40 : ((List.range' 40 4).map selected2626).sum=502900373 := by
  decide +kernel

private theorem paid2626_44 : (∑ i∈Ico 0 44,selected2626 i)=70973818246 :=
  @append_credit selected2626 0 40 4 70470917873 502900373 (by decide) paid2626_40 chunk2626_40

private theorem chunk2626_44 : ((List.range' 44 4).map selected2626).sum=160062578 := by
  decide +kernel

private theorem paid2626_48 : (∑ i∈Ico 0 48,selected2626 i)=71133880824 :=
  @append_credit selected2626 0 44 4 70973818246 160062578 (by decide) paid2626_44 chunk2626_44

private theorem chunk2626_48 : ((List.range' 48 4).map selected2626).sum=13402259 := by
  decide +kernel

private theorem paid2626_52 : (∑ i∈Ico 0 52,selected2626 i)=71147283083 :=
  @append_credit selected2626 0 48 4 71133880824 13402259 (by decide) paid2626_48 chunk2626_48

private theorem chunk2626_52 : ((List.range' 52 4).map selected2626).sum=0 := by
  decide +kernel

private theorem paid2626_56 : (∑ i∈Ico 0 56,selected2626 i)=71147283083 :=
  @append_credit selected2626 0 52 4 71147283083 0 (by decide) paid2626_52 chunk2626_52

private theorem chunk2626_56 : ((List.range' 56 4).map selected2626).sum=0 := by
  decide +kernel

private theorem paid2626_60 : (∑ i∈Ico 0 60,selected2626 i)=71147283083 :=
  @append_credit selected2626 0 56 4 71147283083 0 (by decide) paid2626_56 chunk2626_56

private theorem chunk2626_60 : ((List.range' 60 4).map selected2626).sum=0 := by
  decide +kernel

private theorem paid2626_64 : (∑ i∈Ico 0 64,selected2626 i)=71147283083 :=
  @append_credit selected2626 0 60 4 71147283083 0 (by decide) paid2626_60 chunk2626_60

private theorem chunk2626_64 : ((List.range' 64 4).map selected2626).sum=0 := by
  decide +kernel

private theorem paid2626_68 : (∑ i∈Ico 0 68,selected2626 i)=71147283083 :=
  @append_credit selected2626 0 64 4 71147283083 0 (by decide) paid2626_64 chunk2626_64

private theorem chunk2626_68 : ((List.range' 68 4).map selected2626).sum=0 := by
  decide +kernel

private theorem paid2626_72 : (∑ i∈Ico 0 72,selected2626 i)=71147283083 :=
  @append_credit selected2626 0 68 4 71147283083 0 (by decide) paid2626_68 chunk2626_68

private theorem chunk2626_72 : ((List.range' 72 4).map selected2626).sum=0 := by
  decide +kernel

private theorem paid2626_76 : (∑ i∈Ico 0 76,selected2626 i)=71147283083 :=
  @append_credit selected2626 0 72 4 71147283083 0 (by decide) paid2626_72 chunk2626_72

private theorem chunk2626_76 : ((List.range' 76 4).map selected2626).sum=0 := by
  decide +kernel

private theorem paid2626_80 : (∑ i∈Ico 0 80,selected2626 i)=71147283083 :=
  @append_credit selected2626 0 76 4 71147283083 0 (by decide) paid2626_76 chunk2626_76

private theorem chunk2626_80 : ((List.range' 80 4).map selected2626).sum=0 := by
  decide +kernel

private theorem paid2626_84 : (∑ i∈Ico 0 84,selected2626 i)=71147283083 :=
  @append_credit selected2626 0 80 4 71147283083 0 (by decide) paid2626_80 chunk2626_80

private theorem chunk2626_84 : ((List.range' 84 4).map selected2626).sum=0 := by
  decide +kernel

private theorem paid2626_88 : (∑ i∈Ico 0 88,selected2626 i)=71147283083 :=
  @append_credit selected2626 0 84 4 71147283083 0 (by decide) paid2626_84 chunk2626_84

private theorem chunk2626_88 : ((List.range' 88 4).map selected2626).sum=0 := by
  decide +kernel

private theorem paid2626_92 : (∑ i∈Ico 0 92,selected2626 i)=71147283083 :=
  @append_credit selected2626 0 88 4 71147283083 0 (by decide) paid2626_88 chunk2626_88

private theorem chunk2626_92 : ((List.range' 92 4).map selected2626).sum=0 := by
  decide +kernel

private theorem paid2626_96 : (∑ i∈Ico 0 96,selected2626 i)=71147283083 :=
  @append_credit selected2626 0 92 4 71147283083 0 (by decide) paid2626_92 chunk2626_92

private theorem chunk2626_96 : ((List.range' 96 4).map selected2626).sum=0 := by
  decide +kernel

private theorem paid2626_100 : (∑ i∈Ico 0 100,selected2626 i)=71147283083 :=
  @append_credit selected2626 0 96 4 71147283083 0 (by decide) paid2626_96 chunk2626_96

private theorem chunk2626_100 : ((List.range' 100 2).map selected2626).sum=0 := by
  decide +kernel

private theorem paid2626_102 : (∑ i∈Ico 0 102,selected2626 i)=71147283083 :=
  @append_credit selected2626 0 100 2 71147283083 0 (by decide) paid2626_100 chunk2626_100

theorem refund2626 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2626≤((n+1)^2-1)^4) (higher : 2627≤J) :
    (71147283083:ℝ)*1284*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1284 m :=
  @refund_from_read n A 2626 2627 J 1284 756 71147283083 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2626 2627 1284 756 prefix2626
      change (∑ i∈Ico 0 102,selected2626 i) ≤ _ at bound
      rwa [paid2626_102] at bound)

#print axioms refund2626

private def prefix2636 (i : ℕ) : ℕ := #[208, 204, 200, 196, 192, 188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 124, 120, 116, 112, 108, 104, 100, 96, 92, 88, 84, 80, 76, 72, 68, 64, 60, 56, 52, 48, 44, 40, 36, 32, 28, 24, 20, 16, 12, 8, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2636 (i : ℕ) : ℕ := rowCredit 2636 2637 1284 (min 761 (prefix2636 i)) i

private theorem chunk2636_0 : ((List.range' 0 4).map selected2636).sum=16632459883 := by
  decide +kernel

private theorem paid2636_4 : (∑ i∈Ico 0 4,selected2636 i)=16632459883 :=
  @append_credit selected2636 0 0 4 0 16632459883 (by decide) (by simp only [Ico_self,sum_empty]) chunk2636_0

private theorem chunk2636_4 : ((List.range' 4 4).map selected2636).sum=13949208393 := by
  decide +kernel

private theorem paid2636_8 : (∑ i∈Ico 0 8,selected2636 i)=30581668276 :=
  @append_credit selected2636 0 4 4 16632459883 13949208393 (by decide) paid2636_4 chunk2636_4

private theorem chunk2636_8 : ((List.range' 8 4).map selected2636).sum=11530838485 := by
  decide +kernel

private theorem paid2636_12 : (∑ i∈Ico 0 12,selected2636 i)=42112506761 :=
  @append_credit selected2636 0 8 4 30581668276 11530838485 (by decide) paid2636_8 chunk2636_8

private theorem chunk2636_12 : ((List.range' 12 4).map selected2636).sum=9366495020 := by
  decide +kernel

private theorem paid2636_16 : (∑ i∈Ico 0 16,selected2636 i)=51479001781 :=
  @append_credit selected2636 0 12 4 42112506761 9366495020 (by decide) paid2636_12 chunk2636_12

private theorem chunk2636_16 : ((List.range' 16 4).map selected2636).sum=7447222484 := by
  decide +kernel

private theorem paid2636_20 : (∑ i∈Ico 0 20,selected2636 i)=58926224265 :=
  @append_credit selected2636 0 16 4 51479001781 7447222484 (by decide) paid2636_16 chunk2636_16

private theorem chunk2636_20 : ((List.range' 20 4).map selected2636).sum=5764476197 := by
  decide +kernel

private theorem paid2636_24 : (∑ i∈Ico 0 24,selected2636 i)=64690700462 :=
  @append_credit selected2636 0 20 4 58926224265 5764476197 (by decide) paid2636_20 chunk2636_20

private theorem chunk2636_24 : ((List.range' 24 4).map selected2636).sum=4310097873 := by
  decide +kernel

private theorem paid2636_28 : (∑ i∈Ico 0 28,selected2636 i)=69000798335 :=
  @append_credit selected2636 0 24 4 64690700462 4310097873 (by decide) paid2636_24 chunk2636_24

private theorem chunk2636_28 : ((List.range' 28 4).map selected2636).sum=3077252069 := by
  decide +kernel

private theorem paid2636_32 : (∑ i∈Ico 0 32,selected2636 i)=72078050404 :=
  @append_credit selected2636 0 28 4 69000798335 3077252069 (by decide) paid2636_28 chunk2636_28

private theorem chunk2636_32 : ((List.range' 32 4).map selected2636).sum=2059619911 := by
  decide +kernel

private theorem paid2636_36 : (∑ i∈Ico 0 36,selected2636 i)=74137670315 :=
  @append_credit selected2636 0 32 4 72078050404 2059619911 (by decide) paid2636_32 chunk2636_32

private theorem chunk2636_36 : ((List.range' 36 4).map selected2636).sum=1251486957 := by
  decide +kernel

private theorem paid2636_40 : (∑ i∈Ico 0 40,selected2636 i)=75389157272 :=
  @append_credit selected2636 0 36 4 74137670315 1251486957 (by decide) paid2636_36 chunk2636_36

private theorem chunk2636_40 : ((List.range' 40 4).map selected2636).sum=647958133 := by
  decide +kernel

private theorem paid2636_44 : (∑ i∈Ico 0 44,selected2636 i)=76037115405 :=
  @append_credit selected2636 0 40 4 75389157272 647958133 (by decide) paid2636_40 chunk2636_40

private theorem chunk2636_44 : ((List.range' 44 4).map selected2636).sum=244781171 := by
  decide +kernel

private theorem paid2636_48 : (∑ i∈Ico 0 48,selected2636 i)=76281896576 :=
  @append_credit selected2636 0 44 4 76037115405 244781171 (by decide) paid2636_44 chunk2636_44

private theorem chunk2636_48 : ((List.range' 48 4).map selected2636).sum=38334247 := by
  decide +kernel

private theorem paid2636_52 : (∑ i∈Ico 0 52,selected2636 i)=76320230823 :=
  @append_credit selected2636 0 48 4 76281896576 38334247 (by decide) paid2636_48 chunk2636_48

private theorem chunk2636_52 : ((List.range' 52 4).map selected2636).sum=0 := by
  decide +kernel

private theorem paid2636_56 : (∑ i∈Ico 0 56,selected2636 i)=76320230823 :=
  @append_credit selected2636 0 52 4 76320230823 0 (by decide) paid2636_52 chunk2636_52

private theorem chunk2636_56 : ((List.range' 56 4).map selected2636).sum=0 := by
  decide +kernel

private theorem paid2636_60 : (∑ i∈Ico 0 60,selected2636 i)=76320230823 :=
  @append_credit selected2636 0 56 4 76320230823 0 (by decide) paid2636_56 chunk2636_56

private theorem chunk2636_60 : ((List.range' 60 4).map selected2636).sum=0 := by
  decide +kernel

private theorem paid2636_64 : (∑ i∈Ico 0 64,selected2636 i)=76320230823 :=
  @append_credit selected2636 0 60 4 76320230823 0 (by decide) paid2636_60 chunk2636_60

private theorem chunk2636_64 : ((List.range' 64 4).map selected2636).sum=0 := by
  decide +kernel

private theorem paid2636_68 : (∑ i∈Ico 0 68,selected2636 i)=76320230823 :=
  @append_credit selected2636 0 64 4 76320230823 0 (by decide) paid2636_64 chunk2636_64

private theorem chunk2636_68 : ((List.range' 68 4).map selected2636).sum=0 := by
  decide +kernel

private theorem paid2636_72 : (∑ i∈Ico 0 72,selected2636 i)=76320230823 :=
  @append_credit selected2636 0 68 4 76320230823 0 (by decide) paid2636_68 chunk2636_68

private theorem chunk2636_72 : ((List.range' 72 4).map selected2636).sum=0 := by
  decide +kernel

private theorem paid2636_76 : (∑ i∈Ico 0 76,selected2636 i)=76320230823 :=
  @append_credit selected2636 0 72 4 76320230823 0 (by decide) paid2636_72 chunk2636_72

private theorem chunk2636_76 : ((List.range' 76 4).map selected2636).sum=0 := by
  decide +kernel

private theorem paid2636_80 : (∑ i∈Ico 0 80,selected2636 i)=76320230823 :=
  @append_credit selected2636 0 76 4 76320230823 0 (by decide) paid2636_76 chunk2636_76

private theorem chunk2636_80 : ((List.range' 80 4).map selected2636).sum=0 := by
  decide +kernel

private theorem paid2636_84 : (∑ i∈Ico 0 84,selected2636 i)=76320230823 :=
  @append_credit selected2636 0 80 4 76320230823 0 (by decide) paid2636_80 chunk2636_80

private theorem chunk2636_84 : ((List.range' 84 4).map selected2636).sum=0 := by
  decide +kernel

private theorem paid2636_88 : (∑ i∈Ico 0 88,selected2636 i)=76320230823 :=
  @append_credit selected2636 0 84 4 76320230823 0 (by decide) paid2636_84 chunk2636_84

private theorem chunk2636_88 : ((List.range' 88 4).map selected2636).sum=0 := by
  decide +kernel

private theorem paid2636_92 : (∑ i∈Ico 0 92,selected2636 i)=76320230823 :=
  @append_credit selected2636 0 88 4 76320230823 0 (by decide) paid2636_88 chunk2636_88

private theorem chunk2636_92 : ((List.range' 92 4).map selected2636).sum=0 := by
  decide +kernel

private theorem paid2636_96 : (∑ i∈Ico 0 96,selected2636 i)=76320230823 :=
  @append_credit selected2636 0 92 4 76320230823 0 (by decide) paid2636_92 chunk2636_92

private theorem chunk2636_96 : ((List.range' 96 4).map selected2636).sum=0 := by
  decide +kernel

private theorem paid2636_100 : (∑ i∈Ico 0 100,selected2636 i)=76320230823 :=
  @append_credit selected2636 0 96 4 76320230823 0 (by decide) paid2636_96 chunk2636_96

private theorem chunk2636_100 : ((List.range' 100 2).map selected2636).sum=0 := by
  decide +kernel

private theorem paid2636_102 : (∑ i∈Ico 0 102,selected2636 i)=76320230823 :=
  @append_credit selected2636 0 100 2 76320230823 0 (by decide) paid2636_100 chunk2636_100

theorem refund2636 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2636≤((n+1)^2-1)^4) (higher : 2637≤J) :
    (76320230823:ℝ)*1284*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1284 m :=
  @refund_from_read n A 2636 2637 J 1284 761 76320230823 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2636 2637 1284 761 prefix2636
      change (∑ i∈Ico 0 102,selected2636 i) ≤ _ at bound
      rwa [paid2636_102] at bound)

#print axioms refund2636

end OppermannP2.D9Terminal.H656
