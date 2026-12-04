import OppermannP2.Analytic.AdaptivePackedStep

/-! Iteration over successive adaptive score groups and composition across
checkpoints for both the error and the support profiles. -/

namespace OppermannP2.AdaptivePackedAdvance

open Finset AdaptivePackedStep
open AdaptiveReplay (Orders choose)
open HalfTable.Packed (Rows read)
open LegendreP2.DyadicRosserSchedule (packet)

/-- Pack the scalar seed in both directions. -/
def packSeed (K : ℕ) (seed : Bool → ℕ → ℕ) : Option Rows :=
  (HalfTable.Packed.pack (seed false) 0 K).bind fun lo =>
    (HalfTable.Packed.pack (seed true) 0 K).map fun up => (lo,up)

theorem packSeed_get {K : ℕ} {seed : Bool → ℕ → ℕ} {rows : Rows}
    (checked : packSeed K seed = some rows) (b : Bool) {j : ℕ} (inside : j < K) :
    read rows b j = seed b j := by
  simp only [packSeed, Option.bind_eq_some_iff, Option.map_eq_some_iff] at checked
  obtain ⟨lo, hlo, up, hup, rfl⟩ := checked
  cases b
  · simpa only [HalfTable.Packed.read, HalfTable.Packed.lane, Bool.false_eq_true, ite_false, Nat.zero_add] using
      HalfTable.Packed.pack_digit hlo inside
  · simpa only [HalfTable.Packed.read, HalfTable.Packed.lane, ite_true, Nat.zero_add] using
      HalfTable.Packed.pack_digit hup inside

def advance (K : ℕ) (masks : ℕ → Masks) (coeff : AdaptiveProfiles.Coefficients)
    (kind : ℕ → Output) (start : ℕ) : ℕ → Rows → Option Rows
  | 0, input => some input
  | count+1, input => (advance K masks coeff kind start count input).bind fun old =>
      let v := start+count+1
      step K v ((packet v).ell 1 != 0) (coeff v) (kind v) old (masks v)

theorem advance_congr_masks {K start count : ℕ} {left right : ℕ → Masks}
    (same : ∀ v : ℕ, start < v → v ≤ start+count → left v=right v)
    (coeff : AdaptiveProfiles.Coefficients) (kind : ℕ → Output) (input : Rows) :
    advance K left coeff kind start count input=advance K right coeff kind start count input := by
  induction count with
  | zero => rfl
  | succ count ih =>
    have earlier : ∀ v : ℕ, start < v → v ≤ start+count → left v=right v := by
      intro v lower upper
      exact same v lower (upper.trans (Nat.le_succ _))
    have current := same (start+count+1) (by omega) (by omega)
    simp only [advance.eq_2,ih earlier,current]

theorem advance_append (K : ℕ) (masks : ℕ → Masks) (coeff : AdaptiveProfiles.Coefficients)
    (kind : ℕ → Output) (start a b : ℕ) (input : Rows) :
    advance K masks coeff kind start (a+b) input =
      (advance K masks coeff kind start a input).bind (advance K masks coeff kind (start+a) b) := by
  induction b with
  | zero => simp [advance]
  | succ b ih =>
      rw [Nat.add_succ, advance.eq_2, ih, Option.bind_assoc]
      congr 1
      funext rows
      rw [advance.eq_2, Nat.add_assoc start a b]

theorem advance_join (K : ℕ) (masks : ℕ → Masks) (coeff : AdaptiveProfiles.Coefficients)
    (kind : ℕ → Output) (start a b : ℕ) (w x y : Rows)
    (first : advance K masks coeff kind start a w = some x)
    (second : advance K masks coeff kind (start+a) b x = some y) :
    advance K masks coeff kind start (a+b) w = some y := by
  simpa only [advance_append, first, Option.bind_some] using second

private theorem advance_sound {K start count : ℕ} {masks : ℕ → Masks}
    {coeff : AdaptiveProfiles.Coefficients} {kind : ℕ → Output} {input output : Rows}
    {reference : ℕ → Bool → ℕ → ℕ}
    (checked : advance K masks coeff kind start count input = some output)
    (initial : ∀ b i, i < K → read input b i = reference start b i)
    (next : ∀ v, start < v → v ≤ start+count → ∀ old out,
      step K v ((packet v).ell 1 != 0) (coeff v) (kind v) old (masks v) = some out →
      (∀ b i, i < K → read old b i = reference (v-1) b i) →
      ∀ b i, i < K → read out b i = reference v b i) :
    ∀ b i, i < K → read output b i = reference (start+count) b i := by
  induction count generalizing output with
  | zero =>
      simp only [advance, Option.some.injEq] at checked
      subst output
      exact initial
  | succ count ih =>
      change (advance K masks coeff kind start count input).bind
        (fun old => step K (start+count+1) ((packet (start+count+1)).ell 1 != 0)
          (coeff (start+count+1)) (kind (start+count+1)) old (masks (start+count+1))) =
          some output at checked
      obtain ⟨old, middle, last⟩ := Option.bind_eq_some_iff.mp checked
      have agrees := ih middle (fun v hv bound => next v hv (by omega))
      exact next (start+count+1) (by omega) (by omega) old output last (by simpa using agrees)

private theorem rowWord_agrees {K v i order : ℕ} {b : Bool} {coeff : ℕ → ℕ}
    {old target : Bool → ℕ → ℕ} (inside : i < K)
    (agrees : ∀ b j, j < K → old b j = target b j) :
    AdaptiveWords.rowWord coeff old v b i order = AdaptiveWords.rowWord coeff target v b i order := by
  unfold AdaptiveWords.rowWord
  apply sum_congr rfl
  intro t _
  rw [agrees _ _ ((Nat.sub_le _ _).trans_lt inside)]

def error (K : ℕ) (masks : ℕ → Masks) (start count : ℕ) (input : Rows) : Option Rows :=
  advance K masks (fun v => (packet v).ell)
    (fun v => .error (packet v).rho (packet v).fail) start count input

theorem error_sound {K start count : ℕ} {masks : ℕ → Masks} {orders : Orders}
    {input output : Rows} (checked : error K masks start count input = some output)
    (initial : ∀ b i, i < K → read input b i = AdaptiveReplay.error orders start b i)
    (correct : ∀ v, start < v → v ≤ start+count → MasksCorrect K v orders (masks v)) :
    ∀ b i, i < K → read output b i = AdaptiveReplay.error orders (start+count) b i := by
  apply advance_sound checked initial
  intro v hv top old out last agrees b i inside
  have expand : AdaptiveReplay.error orders v =
      AdaptiveReplay.stepError orders v (AdaptiveReplay.error orders (v-1)) := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
    rfl
  rw [error_get last (by omega) inside b (correct v hv top)]
  rw [expand]
  simp only [AdaptiveReplay.stepError]
  split_ifs
  · exact agrees b i inside
  · cases choose orders v b i with
    | none => rfl
    | some order =>
        exact congrArg
          (fun w => AdaptiveWords.mulWord (w + (packet v).fail (order+1)) (packet v).rho)
          (rowWord_agrees (v := v) (b := b) (order := order) (coeff := (packet v).ell) inside agrees)

def profile (K : ℕ) (masks : ℕ → Masks) (coeff : AdaptiveProfiles.Coefficients)
    (start count : ℕ) (input : Rows) : Option Rows :=
  advance K masks coeff (fun _ => .profile) start count input

theorem profile_sound {K start count : ℕ} {masks : ℕ → Masks} {orders : Orders}
    {input output : Rows} {coeff : AdaptiveProfiles.Coefficients} {seed : Bool → ℕ → ℕ}
    (checked : profile K masks coeff start count input = some output)
    (initial : ∀ b i, i < K → read input b i = AdaptiveProfiles.profile orders coeff seed start b i)
    (correct : ∀ v, start < v → v ≤ start+count → MasksCorrect K v orders (masks v)) :
    ∀ b i, i < K → read output b i = AdaptiveProfiles.profile orders coeff seed (start+count) b i := by
  apply advance_sound checked initial
  intro v hv top old out last agrees b i inside
  have expand : AdaptiveProfiles.profile orders coeff seed v =
      AdaptiveProfiles.stepProfile orders coeff v
        (AdaptiveProfiles.profile orders coeff seed (v-1)) := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
    rfl
  rw [profile_get last (by omega) inside b (correct v hv top)]
  rw [expand]
  simp only [AdaptiveProfiles.stepProfile]
  split_ifs
  · exact agrees b i inside
  · cases choose orders v b i with
    | none => rfl
    | some order =>
        exact rowWord_agrees (v := v) (b := b) (order := order) (coeff := coeff v) inside agrees

end OppermannP2.AdaptivePackedAdvance
