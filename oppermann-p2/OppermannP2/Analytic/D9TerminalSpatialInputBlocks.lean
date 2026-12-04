import OppermannP2.Analytic.D9TerminalSpatialCertificate

/-! Rectangular input blocks for kernel replay with short indexed reads. -/

namespace OppermannP2.D9Terminal

open Lean Elab Term in
elab "terminalSpatialChoiceBlocks% " height:num count:num : term => do
  let raw ← IO.FS.readFile s!"data/terminal-{height.getNat}.spatial.tsv"
  let lines := (raw.splitOn "\n").filter (· != "")
  let n := count.getNat
  unless lines.length = n do throwError "invalid terminal rectangle count"
  let rows ← lines.mapM fun line => do
    let fields ← (line.splitOn "\t").mapM fun field =>
      match field.toNat? with
      | some word => pure word
      | none => throwError m!"invalid rectangle word {field}"
    unless fields.length = 7 ∧ fields[0]! < 4 do throwError "invalid terminal rectangle row"
    pure fields.toArray
  let data := rows.toArray
  let blocks := Array.ofFn (n:=(n+63)/64) fun k =>
    data.extract (k.val*64) ((k.val+1)*64)
  return toExpr blocks

end OppermannP2.D9Terminal
