import OppermannP2.Analytic.ButheBitmapPsiBucket

/-! Adaptive ψ buckets and singleton steps at proper prime powers. -/

namespace OppermannP2.ButheTransfer

open LegendreP2.CompletePrimes

/-- Each ordinary row ends at its stated site, and each proper row advances one
integer site to a nonprime prime power. -/
inductive BitmapPsiRow where
  | ordinary (finish : ℕ)
  | proper
  deriving DecidableEq, Repr

private def bucketDepth (length : ℕ) : ℕ :=
  if length ≤ 8 then 0 else ((length - 1) / 8).log2 + 1

private theorem bucketDepth_pad (length : ℕ) : length ≤ 8 * 2 ^ bucketDepth length := by
  unfold bucketDepth
  split
  · simpa
  · have room : length - 1 < 2 ^ (((length - 1) / 8).log2 + 1) * 8 :=
      (Nat.div_lt_iff_lt_mul (by decide)).mp Nat.lt_log2_self
    rw [Nat.mul_comm] at room
    omega

private def powerSlice (mask origin start finish : ℕ) : ℕ :=
  (mask >>> (start + 1 - origin)) % 2^(finish - start)

private abbrev OrdinaryRowCheck (origin width prime power : ℕ) (s : GapPsiState) (p : ℕ) : Prop :=
  origin ≤ s.site ∧ s.site < p ∧ p ≤ origin + width ∧ (s.site + 1).log2 ≤ 36 ∧
    powerSlice power origin s.site p = powerSlice prime origin s.site p

/-- Check an adaptive row. Ordinary rows look up one anchor log and read the two
bitmap statistics. Proper rows use the already certified single-jump replay. -/
def checkBitmapPsiRow (origin width prime power : ℕ) (s : GapPsiState) :
    BitmapPsiRow → Option GapPsiState
  | .ordinary p =>
    if OrdinaryRowCheck origin width prime power s p then
      let next := bitmapPsiBucketNext s p origin prime (bucketDepth (p - s.site))
      if WidePsiBucketBudget s next then some next else none
    else none
  | .proper =>
    if prime.testBit (s.site + 1 - origin) = false then
      replayWidePsiGaps true origin width power [s.site + 1] s
    else none

private theorem checkBitmapPsiRow_sound {origin width prime power : ℕ} {s fin : GapPsiState}
    {row : BitmapPsiRow} (pr : ∀ i ≤ width, prime.testBit i = true ↔ (origin + i).Prime)
    (pp : CorrectPowerMask origin width power) (pos : 1 ≤ s.site) (old : VerifiedGapPsi s)
    (accepted : checkBitmapPsiRow origin width prime power s row = some fin) :
    VerifiedGapPsi fin ∧ s.site ≤ fin.site := by
  cases row with
  | ordinary p =>
    simp only [checkBitmapPsiRow] at accepted
    split at accepted
    · rename_i geometry
      obtain ⟨initial, before, edge, degree, ordinary⟩ := geometry
      split at accepted
      · rename_i budget
        obtain rfl := (Option.some.inj accepted).symm
        have ord := ordinary_of_equal_mask_slice initial edge pp pr ordinary
        have bound := bitmapPsiBucketNext_sound before initial edge degree (bucketDepth_pad _) pr ord old.1
        exact ⟨extendVerifiedWidePsi_bucket_of_bounds pos old bound budget, before.le⟩
      · contradiction
    · contradiction
  | proper =>
    simp only [checkBitmapPsiRow] at accepted
    split at accepted
    · exact ⟨extendVerifiedWidePsi pp pos old accepted,
        (replayWidePsiGaps_sound pp pos old.1 accepted).2.1⟩
    · contradiction

/-- Check a batch of adaptive rows, starting from the exact accepted carry of its
previous batch. -/
def replayBitmapPsiRows (origin width prime power : ℕ) :
    List BitmapPsiRow → GapPsiState → Option GapPsiState
  | [], s => some s
  | row :: rows, s =>
    match checkBitmapPsiRow origin width prime power s row with
    | none => none
    | some s' => replayBitmapPsiRows origin width prime power rows s'

/-- An accepted batch proves the complete real interval through its terminal
carry, including gaps where no prime occurs. -/
theorem replayBitmapPsiRows_sound {origin width prime power : ℕ} {rows : List BitmapPsiRow}
    {s fin : GapPsiState} (pr : ∀ i ≤ width, prime.testBit i = true ↔ (origin + i).Prime)
    (pp : CorrectPowerMask origin width power) (pos : 1 ≤ s.site) (old : VerifiedGapPsi s)
    (accepted : replayBitmapPsiRows origin width prime power rows s = some fin) : VerifiedGapPsi fin := by
  induction rows generalizing s with
  | nil =>
    simp only [replayBitmapPsiRows, Option.some.injEq] at accepted
    subst fin
    exact old
  | cons row rows ih =>
    simp only [replayBitmapPsiRows] at accepted
    split at accepted
    · contradiction
    · rename_i next hnext
      have first := checkBitmapPsiRow_sound pr pp pos old hnext
      exact ih (pos.trans first.2) first.1 accepted

/-- The low set bit of a nonzero, cropped mask is proposed by a binary search.
The subsequent replay checks all requested ordinary and proper slices. -/
private def proposeLowBit (mask offset : ℕ) : ℕ → ℕ
  | 0 => offset
  | depth + 1 =>
    let half := 2^depth
    let lo := mask % 2^half
    if lo = 0 then proposeLowBit (mask >>> half) (offset + half) depth
    else proposeLowBit lo offset depth

private def proposeOrdinaryRow (origin width prime power : ℕ) (s : GapPsiState) :
    ℕ → ℕ → Option (BitmapPsiRow × GapPsiState)
  | 0, _ => none
  | fuel + 1, length =>
    let row := BitmapPsiRow.ordinary (s.site + length)
    match checkBitmapPsiRow origin width prime power s row with
    | some next => some (row, next)
    | none => if length ≤ 1 then none else
      proposeOrdinaryRow origin width prime power s fuel (length / 2)

private theorem proposeOrdinaryRow_checked {origin width prime power fuel length : ℕ}
    {s fin : GapPsiState} {row : BitmapPsiRow}
    (out : proposeOrdinaryRow origin width prime power s fuel length = some (row, fin)) :
    checkBitmapPsiRow origin width prime power s row = some fin := by
  induction fuel generalizing length with
  | zero => simp [proposeOrdinaryRow] at out
  | succ fuel ih =>
    simp only [proposeOrdinaryRow] at out
    split at out
    · rename_i _ checked
      cases out
      exact checked
    · split at out
      · contradiction
      · exact ih out

private def proposeStep (origin width prime power run : ℕ) (s : GapPsiState) :
    Option (BitmapPsiRow × GapPsiState) :=
  if run = 0 then
    (checkBitmapPsiRow origin width prime power s .proper).map (fun next => (.proper, next))
  else proposeOrdinaryRow origin width prime power s (run.log2 + 1) run

private theorem proposeStep_checked {origin width prime power run : ℕ} {s fin : GapPsiState}
    {row : BitmapPsiRow} (out : proposeStep origin width prime power run s = some (row, fin)) :
    checkBitmapPsiRow origin width prime power s row = some fin := by
  simp only [proposeStep] at out
  split at out
  · simp only [Option.map_eq_some_iff] at out
    obtain ⟨next, check, eq⟩ := out
    cases eq
    exact check
  · exact proposeOrdinaryRow_checked out

/-- Propose an adaptive batch by capping a row at the first proper power and
halving an ordinary bucket when its mixed margins fail. `fuel` limits the
number of rows; the checked proof uses the separate replay. -/
def proposeBitmapPsiRows (origin width prime power limit maxLength : ℕ) :
    ℕ → GapPsiState → Option (List BitmapPsiRow × GapPsiState)
  | 0, s => if s.site = limit then some ([], s) else none
  | fuel + 1, s =>
    if s.site = limit then some ([], s) else do
      let last := min limit (s.site + maxLength)
      let proper := powerSlice power origin s.site last ^^^ powerSlice prime origin s.site last
      let span := last - s.site
      let run := if proper = 0 then span else proposeLowBit proper 0 (span.log2 + 1)
      let (row, next) ← proposeStep origin width prime power run s
      let (tail, endState) ← proposeBitmapPsiRows origin width prime power limit maxLength fuel next
      pure (row :: tail, endState)

/-- A successful proposal supplies rows accepted by the independent replay and
reaches exactly its requested endpoint. Failed proposals supply no certificate. -/
theorem proposeBitmapPsiRows_checked {origin width prime power limit maxLength fuel : ℕ}
    {s fin : GapPsiState} {rows : List BitmapPsiRow}
    (out : proposeBitmapPsiRows origin width prime power limit maxLength fuel s = some (rows, fin)) :
    replayBitmapPsiRows origin width prime power rows s = some fin ∧ fin.site = limit := by
  induction fuel generalizing s rows fin with
  | zero =>
    simp only [proposeBitmapPsiRows] at out
    split at out
    · rename_i reached
      cases out
      exact ⟨rfl, reached⟩
    · contradiction
  | succ fuel ih =>
    simp only [proposeBitmapPsiRows] at out
    split at out
    · rename_i reached
      cases out
      exact ⟨rfl, reached⟩
    · dsimp only [bind, Option.bind] at out
      split at out
      · contradiction
      · rename_i choice proposed
        obtain ⟨row, next⟩ := choice
        dsimp only at out
        split at out
        · contradiction
        · rename_i extension checked
          obtain ⟨tail, last⟩ := extension
          cases out
          have done := ih checked
          rw [replayBitmapPsiRows, proposeStep_checked proposed]
          exact done

end OppermannP2.ButheTransfer
