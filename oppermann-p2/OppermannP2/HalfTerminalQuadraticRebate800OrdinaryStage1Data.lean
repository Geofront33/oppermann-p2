import OppermannP2.HalfTerminalQuadraticOrdinaryPackedData

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage1Data

open OrdinaryPackedRuns (Piece)

set_option Elab.async false

local macro "ordinary800Word%" column:num : term =>
  `(ordinaryRebateColumn% 1 24 $column)

def seedWords : ℕ → Bool → ℕ
  | 0, true => ordinary800Word% 0
  | 0, false => ordinary800Word% 1
  | 1, true => ordinary800Word% 2
  | 1, false => ordinary800Word% 3
  | 2, true => ordinary800Word% 4
  | 2, false => ordinary800Word% 5
  | 3, true => ordinary800Word% 6
  | 3, false => ordinary800Word% 7
  | 4, true => ordinary800Word% 8
  | 4, false => ordinary800Word% 9
  | 5, true => ordinary800Word% 10
  | 5, false => ordinary800Word% 11
  | 6, true => ordinary800Word% 12
  | 6, false => ordinary800Word% 13
  | 7, true => ordinary800Word% 14
  | 7, false => ordinary800Word% 15
  | _, _ => 0

def savedWords : ℕ → Bool → ℕ
  | 0, true => ordinary800Word% 16
  | 0, false => ordinary800Word% 17
  | 1, true => ordinary800Word% 18
  | 1, false => ordinary800Word% 19
  | 2, true => ordinary800Word% 20
  | 2, false => ordinary800Word% 21
  | 3, true => ordinary800Word% 22
  | 3, false => ordinary800Word% 23
  | _, _ => 0

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26281,.truncation 4⟩, ⟨29496,.truncation 2⟩, ⟨29497,.quadratic (2438080639153933)⟩, ⟨29498,.quadratic (2437919336112406)⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27897,.truncation 3⟩, ⟨31098,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26281,.truncation 4⟩, ⟨29496,.truncation 2⟩, ⟨29497,.quadratic (2973775368987261)⟩, ⟨29498,.quadratic (2973725783609638)⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27897,.truncation 3⟩, ⟨31097,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26281,.truncation 4⟩, ⟨29496,.truncation 2⟩, ⟨29497,.quadratic (3509470098820589)⟩, ⟨29498,.quadratic (3509532231106871)⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27897,.truncation 3⟩, ⟨31097,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26280,.truncation 4⟩, ⟨29496,.truncation 2⟩, ⟨29497,.quadratic (4045164828653916)⟩, ⟨29498,.quadratic (4045338678604103)⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨27897,.truncation 3⟩, ⟨31097,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage1Data
