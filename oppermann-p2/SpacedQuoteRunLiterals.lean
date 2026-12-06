import Lean
import Lean.Meta.NatTable

/-! A profile tape stores only its requested fields. The elaborator expands
them to the ordinary 160-bit register layout used by the kernel check. -/
namespace SpacedQuoteRunLiterals

open Lean Elab Term

private def littleEndian (raw : ByteArray) (start count : Nat) : Nat :=
  (List.range count).foldl (fun word i => word + (raw[start+i]!.toNat <<< (8*i))) 0

private def fileAddress (raw : ByteArray) (entry : Nat) : Nat := littleEndian raw entry 4

private partial def pack (raw : ByteArray) (entry count : Nat) : Nat :=
  let origin := fileAddress raw entry
  if count ≤ 16 then
    (List.range count).foldl (fun word i =>
      let position := entry+12*i
      let offset := fileAddress raw position-origin
      word + (littleEndian raw (position+4) 8 <<< (160*offset))) 0
  else
    let left := count/2
    let next := entry+12*left
    let offset := fileAddress raw next-origin
    pack raw entry left + (pack raw next (count-left) <<< (160*offset))

private def decodeWord (raw : ByteArray) (cursor : Nat) : TermElabM (Expr × Nat) := do
  unless cursor+4 ≤ raw.size do throwError "truncated quote profile header"
  let count := littleEndian raw cursor 4
  let first := cursor+4
  let next := first+12*count
  unless 0<count && count≤34048 && next≤raw.size do throwError "invalid quote profile length"
  for i in [0:count] do
    let address := fileAddress raw (first+12*i)
    unless address<34048 && (i=0 || fileAddress raw (first+12*(i-1))<address) do
      throwError "quote profile field offsets are out of order or range"
  return (mkRawNatLit (pack raw first count <<< (160*fileAddress raw first)), next)

private def quoteWords (path : TSyntax `str) : TermElabM (Array Expr) := do
  let raw ← IO.FS.readBinFile path.getString
  let mut cursor := 0
  let mut values := #[]
  while cursor < raw.size do
    let (word, next) ← decodeWord raw cursor
    values := values.push word
    cursor := next
  return values

elab "spacedQuoteWords%" path:str : term => do
  Lean.Meta.mkArrayLit (mkConst ``Nat) (← quoteWords path).toList

/-- All generated accesses have literal indices. A balanced lookup lets the
kernel select a single packed numeral without traversing a large array. -/
elab "spacedQuoteLookup%" path:str : term => do
  let values ← quoteWords path
  unless !values.isEmpty do throwError "empty quote tape"
  let nat := Lean.mkConst ``Nat
  Lean.Meta.withLocalDeclD `index nat fun index => do
    let value ← Lean.mkNatLookupTable index nat values
    Lean.Meta.mkLambdaFVars #[index] value

/-- Read one profile at its byte offset and elaborate its packed word as a
single numeral. The kernel does not need to evaluate a tape lookup. -/
elab "spacedQuoteWord%" path:str offset:num : term => do
  let raw ← IO.FS.readBinFile path.getString
  let (word, _) ← decodeWord raw offset.getNat
  return word

end SpacedQuoteRunLiterals
