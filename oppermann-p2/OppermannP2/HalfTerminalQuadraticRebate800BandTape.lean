import OppermannP2.HalfTerminalQuadraticRebate800EndpointCover

/-! Check batches of affine row covers. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate800RightEndpoints

open Lean Elab Term

set_option Elab.async false
set_option maxRecDepth 50000

structure BandColumn where
  size : ℕ
  records : ℕ

private def lane (record offset bits : ℕ) : ℕ :=
  (record >>> offset) % 2^bits

private def signedLane (record offset : ℕ) : ℤ :=
  let word := lane record offset 64
  if word < 2^63 then (word : ℤ) else (word : ℤ)-2^64

def BandColumn.band (column : BandColumn) (i : ℕ) : EndpointBand :=
  let record := lane column.records (176*i) 176
  ⟨Fin.ofNat 544 (lane record 0 16), Fin.ofNat 544 (lane record 16 16),
    ⟨lane record 32 16, signedLane record 48, signedLane record 112⟩⟩

def BandColumn.bands (column : BandColumn) : List EndpointBand :=
  (List.range column.size).map column.band

def checkBandSlice (guard : ℕ) : ℕ → List BandColumn → Bool
  | _, [] => true
  | score, column :: rest =>
    checkCoverAt guard score 0 column.bands && checkBandSlice guard (score+1) rest

theorem checked_band_column {guard start j : ℕ} {columns : List BandColumn} {column : BandColumn}
    (verified : checkBandSlice guard start columns = true) (loaded : columns[j]? = some column) :
    checkCoverAt guard (start+j) 0 column.bands = true := by
  induction columns generalizing start j with
  | nil => simp at loaded
  | cons first rest ih =>
    obtain ⟨checked, following⟩ := Bool.and_eq_true_iff.mp verified
    cases j with
    | zero =>
      have same : first = column := Option.some.inj loaded
      simpa only [Nat.add_zero, same] using checked
    | succ j =>
      have inside : rest[j]? = some column := loaded
      simpa only [show start+(j+1)=start+1+j by omega] using ih following inside

theorem checkBandSlice_append {guard start : ℕ} {part rest : List BandColumn}
    (left : checkBandSlice guard start part = true)
    (right : checkBandSlice guard (start+part.length) rest = true) :
    checkBandSlice guard start (part++rest) = true := by
  induction part generalizing start with
  | nil => simpa using right
  | cons first following ih =>
    obtain ⟨current, next⟩ := Bool.and_eq_true_iff.mp left
    have nextRight : checkBandSlice guard (start+1+following.length) rest = true := by
      rw [show start+1+following.length=start+(following.length+1) by omega]
      exact right
    exact Bool.and_eq_true_iff.mpr ⟨current, ih next nextRight⟩

private def little (data : ByteArray) (offset length : ℕ) : ℕ :=
  (List.range length).foldl (fun sum i => sum+((data[offset+i]!).toNat <<< (8*i))) 0

elab "ordinaryHeadBands% " start:num ", " count:num : term => do
  let path := "data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase/ordinary-two/affine-head-bands.bin"
  let data ← IO.FS.readBinFile path
  let start := start.getNat
  let count := count.getNat
  unless 1600 ≤ start && start+count ≤ 8193 do
    throwError "invalid head score range"
  let mut cursor := 0
  let mut packed := #[]
  for score in [1600:start+count] do
    unless cursor+4 ≤ data.size && little data cursor 2 == score do
      throwError "bad head certificate at score {score}"
    let size := little data (cursor+2) 2
    cursor := cursor+4
    unless 0 < size && size ≤ 544 && cursor+22*size ≤ data.size do
      throwError "invalid band count at score {score}"
    if start ≤ score then
      let words := little data cursor (22*size)
      packed := packed.push (mkApp2 (mkConst ``BandColumn.mk) (mkRawNatLit size) (mkRawNatLit words))
    cursor := cursor+22*size
  Meta.mkListLit (mkConst ``BandColumn) packed.toList

#print axioms checked_band_column

end OppermannP2.HalfTerminalQuadratic.Rebate800RightEndpoints
