module

public import LegendreP2.SimdImplementation
public import LegendreP2.SimdReadData
public import LegendreP2.SimdBankData
public meta import LegendreP2.SimdBankData

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.FiniteSieve.SimdReadData
open Packed (Pair)
set_option maxRecDepth 25000
set_option maxHeartbeats 0

open Lean Meta Elab Term in
elab "readWord% " k:num "," lane:num : term => do
  let n := 11560
  let some root := (System.FilePath.mk (←getFileName)).parent | throwError "missing source directory"
  let data ← IO.FS.readBinFile (root / ".." / "simd-data" / "snapshots.bin")
  let start := ((k.getNat-8)*2+lane.getNat)*n
  let rec combine (a len : ℕ) : ℕ := Id.run do
    if len ≤ 8 then
      let mut v := 0
      for s in [:len] do
        for j in [:7] do
          v := v ||| (data[7*(start+a+s)+j]!.toNat <<< (160*s+8*j))
      return v
    let lo := len/2
    return (combine a lo) ||| ((combine (a+lo) (len-lo)) <<< (160*lo))
  termination_by len
  decreasing_by all_goals first | omega | exact Nat.div_lt_self (by omega) (by decide)
  return mkNatLit (combine 0 n)

open Lean Meta Elab Term in
elab "readBins% " k:num : term => do
  let xs := SimdReciprocal.bins k.getNat
  let vs := xs.map fun b => mkApp3 (mkConst ``ReciprocalBin.mk)
    (mkNatLit b.score) (mkNatLit b.count) (mkNatLit b.mass)
  mkListLit (mkConst ``ReciprocalBin) vs

noncomputable def s8 : Pair := ⟨readWord% 8,0,readWord% 8,1⟩
def b8 : List ReciprocalBin := readBins% 8
private theorem s8_eq : s8 = snapshot 8 := by rfl
private theorem b8_eq : b8 = SimdReciprocal.bins 8 := by rfl
noncomputable def s9 : Pair := ⟨readWord% 9,0,readWord% 9,1⟩
def b9 : List ReciprocalBin := readBins% 9
private theorem s9_eq : s9 = snapshot 9 := by rfl
private theorem b9_eq : b9 = SimdReciprocal.bins 9 := by rfl
noncomputable def s10 : Pair := ⟨readWord% 10,0,readWord% 10,1⟩
def b10 : List ReciprocalBin := readBins% 10
private theorem s10_eq : s10 = snapshot 10 := by rfl
private theorem b10_eq : b10 = SimdReciprocal.bins 10 := by rfl
noncomputable def s11 : Pair := ⟨readWord% 11,0,readWord% 11,1⟩
def b11 : List ReciprocalBin := readBins% 11
private theorem s11_eq : s11 = snapshot 11 := by rfl
private theorem b11_eq : b11 = SimdReciprocal.bins 11 := by rfl
noncomputable def s12 : Pair := ⟨readWord% 12,0,readWord% 12,1⟩
def b12 : List ReciprocalBin := readBins% 12
private theorem s12_eq : s12 = snapshot 12 := by rfl
private theorem b12_eq : b12 = SimdReciprocal.bins 12 := by rfl
noncomputable def s13 : Pair := ⟨readWord% 13,0,readWord% 13,1⟩
def b13 : List ReciprocalBin := readBins% 13
private theorem s13_eq : s13 = snapshot 13 := by rfl
private theorem b13_eq : b13 = SimdReciprocal.bins 13 := by rfl
noncomputable def s14 : Pair := ⟨readWord% 14,0,readWord% 14,1⟩
def b14 : List ReciprocalBin := readBins% 14
private theorem s14_eq : s14 = snapshot 14 := by rfl
private theorem b14_eq : b14 = SimdReciprocal.bins 14 := by rfl
noncomputable def s15 : Pair := ⟨readWord% 15,0,readWord% 15,1⟩
def b15 : List ReciprocalBin := readBins% 15
private theorem s15_eq : s15 = snapshot 15 := by rfl
private theorem b15_eq : b15 = SimdReciprocal.bins 15 := by rfl
noncomputable def s16 : Pair := ⟨readWord% 16,0,readWord% 16,1⟩
def b16 : List ReciprocalBin := readBins% 16
private theorem s16_eq : s16 = snapshot 16 := by rfl
private theorem b16_eq : b16 = SimdReciprocal.bins 16 := by rfl
noncomputable def s17 : Pair := ⟨readWord% 17,0,readWord% 17,1⟩
def b17 : List ReciprocalBin := readBins% 17
private theorem s17_eq : s17 = snapshot 17 := by rfl
private theorem b17_eq : b17 = SimdReciprocal.bins 17 := by rfl
noncomputable def s18 : Pair := ⟨readWord% 18,0,readWord% 18,1⟩
def b18 : List ReciprocalBin := readBins% 18
private theorem s18_eq : s18 = snapshot 18 := by rfl
private theorem b18_eq : b18 = SimdReciprocal.bins 18 := by rfl
noncomputable def s19 : Pair := ⟨readWord% 19,0,readWord% 19,1⟩
def b19 : List ReciprocalBin := readBins% 19
private theorem s19_eq : s19 = snapshot 19 := by rfl
private theorem b19_eq : b19 = SimdReciprocal.bins 19 := by rfl

noncomputable def flatSnapshot (k : ℕ) : Pair := [s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19].getD (k-8) ⟨0,0⟩
theorem flatSnapshot_eq {k : ℕ} (h1 : 8≤k) (h2 : k≤19) : flatSnapshot k = snapshot k := by
  interval_cases k <;> first | exact s8_eq | exact s9_eq | exact s10_eq | exact s11_eq | exact s12_eq | exact s13_eq | exact s14_eq | exact s15_eq | exact s16_eq | exact s17_eq | exact s18_eq | exact s19_eq

noncomputable def flatBins (k : ℕ) : List ReciprocalBin := [b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19].getD (k-8) []
theorem flatBins_eq {k : ℕ} (h1 : 8≤k) (h2 : k≤19) : flatBins k = SimdReciprocal.bins k := by
  interval_cases k <;> first | exact b8_eq | exact b9_eq | exact b10_eq | exact b11_eq | exact b12_eq | exact b13_eq | exact b14_eq | exact b15_eq | exact b16_eq | exact b17_eq | exact b18_eq | exact b19_eq

end LegendreP2.FiniteSieve.SimdReadData
