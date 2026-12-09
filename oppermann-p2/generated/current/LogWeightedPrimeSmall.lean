import OppermannP2.Analytic.ScoreSieveDirectedTranscendentals

/-!
A directed finite check for the logarithmic mass of odd primes up to 1024.
The scan remembers the least lower bound for the deviation immediately
before an eligible left endpoint, so it tests each prime only once.
-/

namespace OppermannP2.LogWeightedPrimeSmall

open Finset

private def oddPrime (p : ℕ) : Prop := p.Prime ∧ p % 2 = 1

private instance (p : ℕ) : Decidable (oddPrime p) := by
  unfold oddPrime
  infer_instance

private def lower (p : ℕ) : ℚ :=
  ScoreSieveDirectedTranscendentals.logLower (p : ℚ) p.log2 8

private def upper (p : ℕ) : ℚ :=
  ScoreSieveDirectedTranscendentals.logUpper (p : ℚ) p.log2 8

private def lowerWord (x : ℚ) : ℤ := ⌊(100000000 : ℚ) * x⌋
private def upperWord (x : ℚ) : ℤ := ⌈(100000000 : ℚ) * x⌉

private noncomputable def scaled (x : ℤ) : ℝ := (x : ℝ) / 100000000

private theorem lowerWord_sound (x : ℚ) : scaled (lowerWord x) ≤ (x : ℝ) := by
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 100000000)).2
  unfold lowerWord
  conv_rhs => rw [mul_comm]
  exact_mod_cast Int.floor_le ((100000000 : ℚ) * x)

private theorem upperWord_sound (x : ℚ) : (x : ℝ) ≤ scaled (upperWord x) := by
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 100000000)).2
  unfold upperWord
  conv_lhs => rw [mul_comm]
  exact_mod_cast Int.le_ceil ((100000000 : ℚ) * x)

private theorem scaled_mono : Monotone scaled := by
  intro x y h
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

private theorem scaled_add (x y : ℤ) : scaled (x + y) = scaled x + scaled y := by
  simp only [scaled, Int.cast_add, add_div]

private theorem scaled_sub (x y : ℤ) : scaled (x - y) = scaled x - scaled y := by
  simp only [scaled, Int.cast_sub, sub_div]

private theorem rational_bounds {p : ℕ} (hp : 0 < p) :
    (lower p : ℝ) ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ (upper p : ℝ) := by
  have cut : (2 : ℚ)^p.log2 ≤ (p : ℚ) := by
    exact_mod_cast Nat.log2_self_le hp.ne'
  simpa only [lower, upper, Rat.cast_natCast] using
    ScoreSieveDirectedTranscendentals.log_bounds (p : ℚ) p.log2 8 cut

private theorem weight_bounds {p : ℕ} (hp : 0 < p) :
    scaled (lowerWord (lower p / p)) ≤ Real.log (p : ℝ) / p ∧
      Real.log (p : ℝ) / p ≤ scaled (upperWord (upper p / p)) := by
  have pn : 0 ≤ (p : ℝ) := Nat.cast_nonneg _
  constructor
  · exact (lowerWord_sound _).trans (by
      simpa only [Rat.cast_div, Rat.cast_natCast] using
        div_le_div_of_nonneg_right (rational_bounds hp).1 pn)
  · exact (div_le_div_of_nonneg_right (rational_bounds hp).2 pn).trans (by
      simpa only [Rat.cast_div, Rat.cast_natCast] using upperWord_sound (upper p / p))

private structure Scan where
  lowerMass : ℤ
  upperMass : ℤ
  minBefore : ℤ
  good : Bool
  deriving DecidableEq

private def step (p : ℕ) (s : Scan) : Scan :=
  if oddPrime p then
    let low := lower p
    let high := upper p
    let best := min s.minBefore (s.lowerMass - upperWord high)
    let top := s.upperMass + upperWord (high / p)
    ⟨s.lowerMass + lowerWord (low / p), top, best,
      s.good && decide (top - lowerWord low ≤ best + 37000000)⟩
  else s

private def scan : ℕ → Scan
  | 0 => ⟨0, 0, 0, true⟩
  | n+1 => step (n+1) (scan n)

private def terminalCheck : Bool :=
  let s := scan 1024
  s.good && decide (s.upperMass - lowerWord (lower 1024) ≤ s.minBefore + 2000000)

/-- Checkpointing keeps kernel reduction from re-evaluating the preceding
prefix for every field of the scan state. -/
private def chunk (start : ℕ) : ℕ → Scan → Scan
  | 0, s => s
  | n+1, s => step (start+n+1) (chunk start n s)

private theorem chunk_scan (start n : ℕ) :
    chunk start n (scan start) = scan (start+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      chunk start (n+1) (scan start) = step (start+n+1) (chunk start n (scan start)) := rfl
      _ = step (start+n+1) (scan (start+n)) := congrArg (step (start+n+1)) ih
      _ = scan (start+(n+1)) := rfl

private def validTail (n : ℕ) (s : Scan) : Bool :=
  s.good && decide (s.upperMass - lowerWord (lower n) ≤ s.minBefore + 2000000)

private def validate (start : ℕ) (s : Scan) : List Scan → Bool
  | [] => validTail start s
  | next :: rest => decide (chunk start 16 s = next) && validate (start+16) next rest

private theorem validate_sound (rows : List Scan) (start : ℕ) (s : Scan)
    (stateCorrect : s = scan start) (check : validate start s rows = true) :
    validTail (start+16*rows.length) (scan (start+16*rows.length)) = true := by
  induction rows generalizing start s with
  | nil => simpa only [validate, List.length_nil, Nat.mul_zero, Nat.add_zero, stateCorrect] using check
  | cons next rest ih =>
    simp only [validate, Bool.and_eq_true, decide_eq_true_eq] at check
    have nextCorrect : next = scan (start+16) := by
      rw [← check.1, stateCorrect, chunk_scan]
    have endAt : start+16*(next :: rest).length = start+16+16*rest.length := by
      simp only [List.length_cons, Nat.mul_succ]
      omega
    rw [endAt]
    exact ih (start+16) next nextCorrect check.2

private def checkpoints : List Scan := [
  ⟨138118369, 138152680, -143198952, true⟩,
  ⟨206587489, 206649399, -152934599, true⟩,
  ⟨242342858, 242405025, -155010617, true⟩,
  ⟨263476052, 263552983, -158066193, true⟩,
  ⟨287163773, 287240709, -158066193, true⟩,
  ⟨297531066, 297608043, -158066193, true⟩,
  ⟨319985882, 320065870, -159948306, true⟩,
  ⟨327979665, 328067033, -160574460, true⟩,
  ⟨338842396, 338929767, -160574460, true⟩,
  ⟨348743988, 348831362, -161552238, true⟩,
  ⟨357912428, 357999818, -161552238, true⟩,
  ⟨366432323, 366519831, -161552238, true⟩,
  ⟨374500688, 374588556, -161552238, true⟩,
  ⟨379461261, 379550205, -163752413, true⟩,
  ⟨388852254, 388945850, -163752413, true⟩,
  ⟨393327131, 393424988, -163752413, true⟩,
  ⟨401752013, 401849874, -163752413, true⟩,
  ⟨407783732, 407881596, -163752413, true⟩,
  ⟨409722357, 409820222, -163752413, true⟩,
  ⟨417085906, 417183775, -163752413, true⟩,
  ⟨418838811, 418936682, -163752413, true⟩,
  ⟨423929186, 424027072, -164367352, true⟩,
  ⟨428838954, 428936877, -164367352, true⟩,
  ⟨433546099, 433644118, -164367352, true⟩,
  ⟨436586374, 436684516, -164367352, true⟩,
  ⟨439551365, 439649704, -164367352, true⟩,
  ⟨443834826, 443933732, -164367352, true⟩,
  ⟨447997872, 448097659, -164367352, true⟩,
  ⟨453353218, 453454971, -164367352, true⟩,
  ⟨455957022, 456060193, -164367352, true⟩,
  ⟨458488626, 458593778, -164367352, true⟩,
  ⟨462192609, 462301711, -164367352, true⟩,
  ⟨464590188, 464699292, -164367352, true⟩,
  ⟨465753481, 465862586, -164751741, true⟩,
  ⟨468041141, 468150248, -165350494, true⟩,
  ⟨471392600, 471501710, -165350494, true⟩,
  ⟨473580513, 473689625, -165350494, true⟩,
  ⟨477845358, 477954474, -165350494, true⟩,
  ⟨480972172, 481081291, -165350494, true⟩,
  ⟨481993931, 482103052, -165350494, true⟩,
  ⟨486000770, 486109896, -165350494, true⟩,
  ⟨487968117, 488077246, -165350494, true⟩,
  ⟨490853975, 490963110, -165350494, true⟩,
  ⟨492734894, 492844036, -165350494, true⟩,
  ⟨494575541, 494684694, -165350494, true⟩,
  ⟨496381869, 496491039, -165350494, true⟩,
  ⟨499047074, 499156280, -165350494, true⟩,
  ⟨500794628, 500903868, -165350494, true⟩,
  ⟨502519045, 502628330, -165350494, true⟩,
  ⟨504204554, 504313908, -165350494, true⟩,
  ⟨505858090, 505967543, -165392464, true⟩,
  ⟨509113928, 509223640, -165392464, true⟩,
  ⟨509916292, 510026086, -165392464, true⟩,
  ⟨513065090, 513175329, -165392464, true⟩,
  ⟨513837700, 513948087, -165392464, true⟩,
  ⟨516140604, 516251477, -165392464, true⟩,
  ⟨517639226, 517750552, -165392464, true⟩,
  ⟨518381553, 518493136, -165392464, true⟩,
  ⟨520574575, 520687100, -165392464, true⟩,
  ⟨522017646, 522130908, -165392464, true⟩,
  ⟨523436402, 523550569, -165593820, true⟩,
  ⟨525537303, 525653046, -165593820, true⟩,
  ⟨526229527, 526345867, -165593820, true⟩,
  ⟨528954998, 529074174, -165744073, true⟩
]

private theorem checked_step {start : ℕ} {s next : Scan} {rows : List Scan}
    (h : chunk start 16 s = next) (t : validate (start+16) next rows = true) :
    validate start s (next :: rows) = true := by
  simp only [validate, h, decide_true, Bool.true_and, t]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkpoints_checked : validate 0 ⟨0, 0, 0, true⟩ checkpoints = true := by
  unfold checkpoints
  repeat'
    apply checked_step
    · decide +kernel
  decide +kernel

private theorem terminal_checked : terminalCheck = true := by
  have endAt : 0+16*checkpoints.length = 1024 := rfl
  simpa only [endAt, validTail, terminalCheck] using
    validate_sound checkpoints 0 _ rfl checkpoints_checked

private theorem terminal_conjunction :
    (scan 1024).good = true ∧
      (scan 1024).upperMass - lowerWord (lower 1024) ≤ (scan 1024).minBefore + 2000000 := by
  simpa only [terminalCheck, Bool.and_eq_true, decide_eq_true_eq] using terminal_checked

private theorem terminal_good : (scan 1024).good = true := terminal_conjunction.1

private theorem terminal_bound :
    (scan 1024).upperMass - lowerWord (lower 1024) ≤ (scan 1024).minBefore + 2000000 :=
  terminal_conjunction.2

private theorem predecessor_good (n : ℕ) (h : (scan (n+1)).good = true) :
    (scan n).good = true := by
  by_cases hp : oddPrime (n+1)
  · simp only [scan, step, hp, ite_true, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  · simpa only [scan, step, hp, ite_false] using h

private theorem good_at {n : ℕ} (h : n ≤ 1024) : (scan n).good = true := by
  have past {m} (h : n ≤ m) (pass : (scan m).good = true) : (scan n).good = true := by
    induction h with
    | refl => exact pass
    | step _ ih => exact ih (predecessor_good _ pass)
  exact past h terminal_good

private theorem min_step (n : ℕ) : (scan (n+1)).minBefore ≤ (scan n).minBefore := by
  by_cases hp : oddPrime (n+1)
  · simp only [scan, step, hp, ite_true]
    exact min_le_left _ _
  · simp [scan, step, hp]

private theorem min_anti : Antitone (fun n => (scan n).minBefore) := by
  intro a b h
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (min_step _).trans ih

private theorem left_test {a : ℕ} (ha : oddPrime a) :
    (scan a).minBefore ≤ (scan (a-1)).lowerMass - upperWord (upper a) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.1.ne_zero
  simp only [scan, step, ha, ite_true]
  exact min_le_right _ _

private theorem right_test {b : ℕ} (hb : oddPrime b) (endAt : b ≤ 1024) :
    (scan b).upperMass - lowerWord (lower b) ≤ (scan b).minBefore + 37000000 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.1.ne_zero
  have checked := good_at endAt
  simp only [scan, step, hb, ite_true, Bool.and_eq_true, decide_eq_true_eq] at checked ⊢
  exact checked.2

private noncomputable def logMass (p : ℕ) : ℝ :=
  if oddPrime p then Real.log (p : ℝ) / p else 0

private noncomputable def partialMass (n : ℕ) : ℝ :=
  ∑ p ∈ range (n+1), logMass p

private theorem prefix_sound (n : ℕ) :
    scaled (scan n).lowerMass ≤ partialMass n ∧ partialMass n ≤ scaled (scan n).upperMass := by
  induction n with
  | zero => simp [scan, scaled, partialMass, logMass, oddPrime]
  | succ n ih =>
    have add : partialMass (n+1) = partialMass n + logMass (n+1) := sum_range_succ _ _
    by_cases hp : oddPrime (n+1)
    · rw [add]
      simp only [scan, step, hp, ite_true, scaled_add, logMass]
      exact ⟨add_le_add ih.1 (weight_bounds hp.1.pos).1,
        add_le_add ih.2 (weight_bounds hp.1.pos).2⟩
    · simpa [add, scan, step, logMass, hp] using ih

private theorem prefix_difference {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) {error : ℤ}
    (check : (scan b).upperMass - lowerWord (lower b) ≤ (scan b).minBefore + error)
    (active : oddPrime a) :
    partialMass b - partialMass (a-1) ≤ Real.log (b : ℝ) - Real.log (a : ℝ) + scaled error := by
  have hb : 0 < b := ha.trans_le hab
  have relation := (min_anti hab).trans (left_test active)
  have h := scaled_mono (check.trans (add_le_add relation (le_refl error)))
  rw [scaled_sub, scaled_add, scaled_sub] at h
  have lowLog := (lowerWord_sound (lower b)).trans (rational_bounds hb).1
  have highLog := (rational_bounds ha).2.trans (upperWord_sound (upper a))
  linarith only [h, lowLog, highLog, (prefix_sound b).2, (prefix_sound (a-1)).1]

private theorem sum_le_prefix {S : Finset ℕ} {a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (sub : ∀ p ∈ S, oddPrime p ∧ a ≤ p ∧ p ≤ b) :
    (∑ p ∈ S, Real.log (p : ℝ) / p) ≤ partialMass b - partialMass (a-1) := by
  have rewrite : (∑ p ∈ S, Real.log (p : ℝ) / p) = ∑ p ∈ S, logMass p := by
    apply sum_congr rfl
    intro p hp
    simp only [logMass, (sub p hp).1, ite_true]
  rw [rewrite]
  have within : S ⊆ Ico a (b+1) := fun p hp =>
    mem_Ico.mpr ⟨(sub p hp).2.1, Nat.lt_succ_of_le (sub p hp).2.2⟩
  have addition := sum_le_sum_of_subset_of_nonneg within (f := logMass) (by
    intro p hp _
    by_cases hp' : oddPrime p
    · rw [logMass, ite_eq_left hp']
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp'.1.one_le))
        (Nat.cast_nonneg _)
    · simp only [logMass, ite_eq_right hp', le_rfl])
  have diff := sum_Ico_eq_sub logMass (m := a) (n := b+1) (by omega)
  have hₐ : a-1+1 = a := by omega
  simpa only [diff, partialMass, hₐ] using addition

private theorem empty_bound {A B : ℝ} (hA : 1 ≤ A) (hab : A ≤ B)
    {e : ℝ} (he : 0 ≤ e) : 0 ≤ Real.log B - Real.log A + e :=
  add_nonneg (sub_nonneg.mpr (Real.log_le_log (zero_lt_one.trans_le hA) hab)) he

/-- The odd-prime logarithmic mass on a closed subinterval of [1,1024]. -/
theorem mass_le (S : Finset ℕ) {A B : ℝ} (hA : 1 ≤ A) (hab : A ≤ B) (hB : B ≤ 1024)
    (hS : ∀ p ∈ S, p.Prime ∧ Odd p ∧ A ≤ (p : ℝ) ∧ (p : ℝ) ≤ B) :
    (∑ p ∈ S, Real.log (p : ℝ) / p) ≤ Real.log B - Real.log A + 0.37 := by
  by_cases hs : S.Nonempty
  · let a := S.min' hs
    let b := S.max' hs
    have ha := hS a (S.min'_mem hs)
    have hb := hS b (S.max'_mem hs)
    have haa : oddPrime a := ⟨ha.1, Nat.odd_iff.mp ha.2.1⟩
    have hbb : oddPrime b := ⟨hb.1, Nat.odd_iff.mp hb.2.1⟩
    have ab : a ≤ b := S.min'_le b (S.max'_mem hs)
    have last : b ≤ 1024 := by exact_mod_cast hb.2.2.2.trans hB
    have h := (sum_le_prefix (S := S) haa.1.pos ab (fun p hp =>
      ⟨⟨(hS p hp).1, Nat.odd_iff.mp (hS p hp).2.1⟩,
        S.min'_le p hp, S.le_max' p hp⟩)).trans
      (prefix_difference haa.1.pos ab (right_test hbb last) haa)
    have lo := Real.log_le_log (zero_lt_one.trans_le hA) ha.2.2.1
    have hi := Real.log_le_log (by exact_mod_cast hbb.1.pos) hb.2.2.2
    norm_num [scaled] at h
    linarith only [h, lo, hi]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, sum_empty]
    exact empty_bound hA hab (by norm_num)

/-- The same mass with a tighter error at the fixed right endpoint 1024. -/
theorem mass_le_1024 (S : Finset ℕ) {A : ℝ} (hA : 1 ≤ A) (hab : A ≤ 1024)
    (hS : ∀ p ∈ S, p.Prime ∧ Odd p ∧ A ≤ (p : ℝ) ∧ (p : ℝ) ≤ 1024) :
    (∑ p ∈ S, Real.log (p : ℝ) / p) ≤ Real.log 1024 - Real.log A + 0.02 := by
  by_cases hs : S.Nonempty
  · let a := S.min' hs
    have ha := hS a (S.min'_mem hs)
    have haa : oddPrime a := ⟨ha.1, Nat.odd_iff.mp ha.2.1⟩
    have ab : a ≤ 1024 := by exact_mod_cast ha.2.2.2
    have h := (sum_le_prefix (S := S) haa.1.pos ab (fun p hp =>
      ⟨⟨(hS p hp).1, Nat.odd_iff.mp (hS p hp).2.1⟩, S.min'_le p hp,
        by exact_mod_cast (hS p hp).2.2.2⟩)).trans
      (prefix_difference haa.1.pos ab terminal_bound haa)
    have lo := Real.log_le_log (zero_lt_one.trans_le hA) ha.2.2.1
    norm_num [scaled] at h
    linarith only [h, lo]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, sum_empty]
    exact empty_bound hA hab (by norm_num)

#print axioms mass_le
#print axioms mass_le_1024

end OppermannP2.LogWeightedPrimeSmall
