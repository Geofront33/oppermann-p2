import OppermannP2.Analytic.GreavesExactNoPsi
import OppermannP2.HalfGreavesThirtySixRows

/-! The shared Greaves tables up to the last cutoff with exact finite prime groups. -/

namespace OppermannP2.HalfGreaves

open FullExact (PacketMargin packetCount firstFamilyRow)
open CachedProfile (profile4096 row4096 row_of_columns_with_prefix)
open private FullExact.Family9216.margin19 FullExact.Family9216.margin20 from
  OppermannP2.HalfGreavesFamily9216Final
open private FullExact.Family9216.margin18 from OppermannP2.HalfGreavesFamily9216Transfer

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 16000

private theorem earlyShared (prefixError : MarkPrefixBound) (i : Fin 36)
    (lower : 17 ≤ i.val) (upper : i.val < 20) {n : ℕ}
    (height : InFiniteScore (firstFamilyRow i).lo (firstFamilyRow i).hi n) : HoldsAt n := by
  let B := FullExact.Family9216.bounds
  have bits : (firstFamilyRow i).bits = 10 := by
    simp [firstFamilyRow,show ¬ i.val < 17 by omega,show i.val < 27 by omega]
  have fit : packetCount (firstFamilyRow i) ≤ 256 := by
    unfold FullExact.packetCount Reduced.Y Reduced.Z
    rw [bits,show (firstFamilyRow i).hi = 7040+128*i.val+128 from rfl]
    omega
  have checked (c : ℕ) (hc : c < packetCount (firstFamilyRow i)) :
      FullExact.checkBound B (firstFamilyRow i).bits 17 20 c = true := by
    rw [bits]
    exact FullExact.Family9216.at_column FullExact.Family9216.through256 (hc.trans_le fit)
  have margin : PacketMargin (firstFamilyRow i) (FullExact.boundCost B i) := by
    by_cases first : i.val=17
    · rw [show i=⟨17,by decide⟩ from Fin.ext first]
      exact FullExact.Family9216.margin18
    by_cases second : i.val=18
    · rw [show i=⟨18,by decide⟩ from Fin.ext second]
      exact FullExact.Family9216.margin19
    have last : i.val=19 := by omega
    rw [show i=⟨19,by decide⟩ from Fin.ext last]
    exact FullExact.Family9216.margin20
  exact FullExact.row_from_bounds_with_prefix prefixError i lower upper checked margin height

private theorem laterShared (prefixError : MarkPrefixBound) (i : Fin 16) {n : ℕ}
    (height : InFiniteScore (profile4096.row i).lo (profile4096.row i).hi n) : HoldsAt n := by
  let B := CachedProfile.Family9600.bounds
  have fit : packetCount (profile4096.row i) ≤ 312 := by
    change packetCount (row4096 i) ≤ 312
    have bounds := i.isLt
    unfold packetCount row4096 Reduced.Y Reduced.Z
    dsimp
    omega
  have checked (c : ℕ) (hc : c < packetCount (profile4096.row i)) :
      CachedProfile.checkColumn profile4096 DescriptorCache.descriptors4096 B c = true := by
    have valid : c < 312 := hc.trans_le fit
    have established := CachedProfile.Family9600.through312 ⟨c,valid⟩
    simpa only [Nat.zero_add,CachedProfile.Family9600.check] using established
  have margin : PacketMargin (profile4096.row i) (CachedProfile.cost profile4096 B i) := by
    fin_cases i
    · exact CachedProfile.Family9600.R21.positive
    · exact CachedProfile.Family9600.R22.positive
    · exact CachedProfile.Family9600.R23.positive
    · exact CachedProfile.Family9600.R24.positive
    · exact CachedProfile.Family9600.R25.positive
    · exact CachedProfile.Family9600.R26.positive
    · exact CachedProfile.Family9600.R27.positive
    · exact CachedProfile.Family9600.R28.positive
    · exact CachedProfile.Family9600.R29.positive
    · exact CachedProfile.Family9600.R30.positive
    · exact CachedProfile.Family9600.R31.positive
    · exact CachedProfile.Family9600.R32.positive
    · exact CachedProfile.Family9600.R33.positive
    · exact CachedProfile.Family9600.R34.positive
    · exact CachedProfile.Family9600.R35.positive
    · exact CachedProfile.Family9600.R36.positive

  exact row_of_columns_with_prefix prefixError DescriptorCache.descriptors4096_verified
    i checked margin height

/-- The original exact-group rows give both witnesses up to and including 2^91 - 1. -/
theorem initial_through91 {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 2^91-1) : HoldsAt n := by
  by_cases covered : n ≤ 2^72-1
  · exact initial_through72 lo covered
  have prefixError : MarkPrefixBound := SchoenfeldUpstream.greaves_mark_prefix_error_without_finite_psi
  apply FullExact.first_36_of_rows (n:=n) _ (by omega) hi
  intro i height
  have lower : 17 ≤ i.val := by
    by_contra! small
    have upper : (firstFamilyRow i).hi ≤ 72*128 := by unfold firstFamilyRow; dsimp; omega
    have endScore := height.2.trans (Nat.pow_le_pow_right (by decide : 0 < 2) upper)
    rw [pow_mul 2 72 128] at endScore
    have bound := (Nat.pow_le_pow_iff_left (by decide : (128:ℕ) ≠ 0)).mp endScore
    omega
  by_cases early : i.val < 20
  · exact earlyShared prefixError i lower early height
  let j : Fin 16 := ⟨i.val-20,by have bound := i.isLt; omega⟩
  have equalLo : (profile4096.row j).lo = (firstFamilyRow i).lo := by
    change 9600+128*(i.val-20) = 7040+128*i.val
    omega
  have equalHi : (profile4096.row j).hi = (firstFamilyRow i).hi := by
    change 9600+128*(i.val-20)+128 = 7040+128*i.val+128
    omega
  exact laterShared prefixError j (by rwa [equalLo,equalHi])

#print axioms initial_through91

end OppermannP2.HalfGreaves
