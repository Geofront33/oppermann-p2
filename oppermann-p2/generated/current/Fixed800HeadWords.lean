import SharedWordReader
import SharedZeroWords
import OppermannP2.Analytic.FourierRadixCertificate

/-! Both the physical check and the payment check read these head words. -/

namespace OppermannP2.FiniteFeeChord.Zero800.Fixed

open FourierRadixCertificate

def head00 : ℕ := sharedWord% "head0to137-0-160.bin"
def head01 : ℕ := sharedWord% "head0to137-1-160.bin"
def head10 : ℕ := sharedWord% "head137to275-0-160.bin"
def head11 : ℕ := sharedWord% "head137to275-1-160.bin"
def head20 : ℕ := sharedWord% "head275to413-0-160.bin"
def head21 : ℕ := sharedWord% "head275to413-1-160.bin"
def head30 : ℕ := sharedWord% "head413to551-0-160.bin"
def head31 : ℕ := sharedWord% "head413to551-1-160.bin"

def headWord : ℕ → ℕ → ℕ
  | 0, 0 => head00
  | 0, 1 => head01
  | 1, 0 => head10
  | 1, 1 => head11
  | 2, 0 => head20
  | 2, 1 => head21
  | 3, 0 => head30
  | 3, 1 => head31
  | _, _ => 0

def headAt (chord side k : ℕ) : ℕ :=
  readDigit (headWord chord side) 160 (k-firstScore)

def chordAt (row : ℕ) : ℕ :=
  if row ≤ 137 then 0 else if row ≤ 275 then 1 else if row ≤ 413 then 2 else 3

end OppermannP2.FiniteFeeChord.Zero800.Fixed
