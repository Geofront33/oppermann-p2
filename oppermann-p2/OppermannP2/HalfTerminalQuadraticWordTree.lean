import OppermannP2.HalfTerminalQuadraticMarkCheck

/-! A concrete marked checkpoint with packed signed rows and logarithmic address lookup. -/

namespace OppermannP2.HalfTerminalQuadratic

open LegendreP2 LegendreP2.FiniteSieve

inductive WordTree where
  | vacant
  | packed (words : ℕ)
  | branch (span : ℕ) (lower upper : WordTree)
  deriving Inhabited

def WordTree.lookup : WordTree → ℕ → ℕ
  | .vacant,_ => 0
  | .packed page,i => (page >>> (640*i)) &&& (2^640-1)
  | .branch span lower upper,i =>
    if i < span then lower.lookup i else upper.lookup (i-span)

def signedDigit (words column : ℕ) : ℤ :=
  let u := (words >>> (64*column)).toUInt64
  let magnitude := (u >>> 1).toNat
  if u &&& 1 = 0 then (magnitude:ℤ) else -(magnitude:ℤ)

def WordTree.hard (cache : WordTree) (start : ℕ) : Table :=
  ⟨fun s => signedDigit (cache.lookup (s-start)) 0,
   fun s => signedDigit (cache.lookup (s-start)) 1⟩

def WordTree.read (cache : WordTree) (start : ℕ) : TerminalWords :=
  ⟨cache.hard start,fun m s up =>
    signedDigit (cache.lookup (s-start)) (2+2*m+(if up then 0 else 1))⟩

def WordTree.readStride (cache : WordTree) (stepSize start : ℕ) : TerminalWords :=
  let t := cache.read start
  ⟨⟨fun s=>t.hard.pos (s/stepSize),fun s=>t.hard.neg (s/stepSize)⟩,
   fun m s up=>t.marks m (s/stepSize) up⟩

end OppermannP2.HalfTerminalQuadratic
