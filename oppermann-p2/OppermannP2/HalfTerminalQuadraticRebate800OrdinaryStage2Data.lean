import OppermannP2.HalfTerminalQuadraticOrdinaryPackedData

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage2Data

open OrdinaryPackedRuns (Piece)
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.Joint.Packed (biasWord)

set_option Elab.async false

local macro "ordinary800Word%" column:num : term =>
  `(ordinaryRebateColumn% 2 18 $column)

def highWords : ℕ → Bool → ℕ
  | 4, true => ordinary800Word% 0
  | 4, false => ordinary800Word% 1
  | 5, true => ordinary800Word% 2
  | 5, false => ordinary800Word% 3
  | 6, true => ordinary800Word% 4
  | 6, false => ordinary800Word% 5
  | 7, true => ordinary800Word% 6
  | 7, false => ordinary800Word% 7
  | _, _ => 0

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []


def savedWords : ℕ → Bool → ℕ
  | 0, true => ordinary800Word% 8
  | 0, false => ordinary800Word% 9
  | 1, true => ordinary800Word% 10
  | 1, false => ordinary800Word% 11
  | 2, true => ordinary800Word% 12
  | 2, false => ordinary800Word% 13
  | 3, true => ordinary800Word% 14
  | 3, false => ordinary800Word% 15
  | _, _ => 0

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26285,.truncation 4⟩, ⟨29494,.truncation 2⟩, ⟨29495,.quadratic (2438403900086271)⟩, ⟨32336,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27893,.truncation 3⟩, ⟨31096,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26285,.truncation 4⟩, ⟨29494,.truncation 2⟩, ⟨29495,.neighbor⟩, ⟨33136,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27892,.truncation 3⟩, ⟨27893,.neighbor⟩, ⟨31094,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26285,.truncation 4⟩, ⟨29493,.truncation 2⟩, ⟨29494,.quadratic (3509284819984563)⟩, ⟨29495,.neighbor⟩, ⟨33936,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27892,.truncation 3⟩, ⟨27893,.neighbor⟩, ⟨31094,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26285,.truncation 4⟩, ⟨29493,.truncation 2⟩, ⟨29494,.quadratic (4044644764236830)⟩, ⟨29495,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27892,.truncation 3⟩, ⟨27893,.neighbor⟩, ⟨31094,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def hardWords : Pair := ⟨ordinary800Word% 16 - biasWord 34176,ordinary800Word% 17 - biasWord 34176⟩

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage2Data
