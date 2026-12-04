import OppermannP2.Analytic.TailEarlyRows
import Lean

namespace OppermannP2.TailEarlyArchive

open Lean Elab Term Command Meta Finset

private abbrev levels : ℕ := 28252
private abbrev lowerStart : ℕ := 7899
private abbrev lowerEnd : ℕ := 7927
private abbrev upperStart : ℕ := 214
private abbrev upperEnd : ℕ := 6140

/-- Fixed-size packed leaves keep word access local during kernel reduction.
Each leaf stores at most sixteen of the actual 64-bit checkpoint words. -/
private inductive Words
  | packed (start count bits : ℕ)
  | branch (cut : ℕ) (below above : Words)

private def Words.word (i : ℕ) : Words → ℕ
  | .packed start count bits =>
    (bits >>> (64*min (i-start) (count-1))) &&& (2^64-1)
  | .branch cut l r => if i<cut then l.word i else r.word i

private def readWord (bytes : ByteArray) (i : ℕ) : ℕ :=
  (List.range 8).foldl (fun x j => x + (bytes[8*i+j]!.toNat <<< (8*j))) 0

private partial def wordsExpr (bytes : ByteArray) (offset start count : ℕ) : Expr := Id.run do
  if count ≤ 16 then
    let bits := (List.range count).foldl (fun x j => x + (readWord bytes (offset+start+j) <<< (64*j))) 0
    return mkApp3 (mkConst ``Words.packed) (mkRawNatLit start) (mkRawNatLit count) (mkRawNatLit bits)
  let pivot := count/2
  return mkApp3 (mkConst ``Words.branch) (mkRawNatLit (start+pivot))
    (wordsExpr bytes offset start pivot) (wordsExpr bytes offset (start+pivot) (count-pivot))

private def readArchive (path : String) : IO ByteArray := do
  let some dir := (System.FilePath.mk path).parent | throw (IO.userError "missing source directory")
  let bytes ← IO.FS.readBinFile (dir/".."/".."/"data"/"1792.bin")
  unless bytes.size == 2*levels*8 do throw (IO.userError "wrong A10 checkpoint size")
  return bytes

elab "a10ArchiveWords%" side:num : term => do
  let bytes ← readArchive (← getFileName)
  return if side.getNat == 0 then wordsExpr bytes 0 lowerStart (lowerEnd-lowerStart)
    else wordsExpr bytes levels upperStart (upperEnd-upperStart)

set_option maxRecDepth 10000 in
private def lower : Words := a10ArchiveWords% 0

set_option maxRecDepth 10000 in
private def upper : Words := a10ArchiveWords% 1

/-- Read a lower-side deviation from the relevant slice of the checkpoint. -/
def lowerWord (i : ℕ) : ℕ := lower.word i

/-- Read an upper-side deviation from the relevant slice of the checkpoint. -/
def upperWord (i : ℕ) : ℕ := upper.word i

private theorem sample_lower : lowerWord 7899 = 2250691368582 := by decide +kernel
private theorem sample_upper : upperWord 214 = 7830748311591459 := by decide +kernel

private abbrev Q : ℕ := TailEarlyRows.unit
private abbrev denom : ℕ := 3813500*512
private abbrev G : ℕ := 11*denom/20
private abbrev U : ℕ := 31*denom/250
private abbrev β : ℕ := 14*denom/29
private abbrev V : ℕ := 125*denom/263
private abbrev τ : ℕ := 2*β-G

private def up (n d : ℕ) : ℕ := (n+d-1)/d
private def eta (t : ℕ) : ℕ := min (G-t) (2*(β-t))

private def bin (k : ℕ) : ℕ × ℕ × ℕ :=
  let start := if k<512 then U else τ
  let stop := if k<512 then τ else V
  let step := (stop-start)/512
  let left := start+(k%512)*step
  let right := left+step
  let weight := Q-Q*263*left/(125*denom)
  let mass := up (Q*step) left + up (5*Q) ((2500*left/denom)^3)
  (left, right, up (weight*mass) Q)

def massWord (k : ℕ) : ℕ := (bin k).2.2
def baseWord (c : ℕ) : ℕ := lowerWord ((c-1)*G/U)
def deviationWord (c k : ℕ) : ℕ := upperWord ((c-1)*eta (bin k).2.1/U)

private def binLoss (c k : ℕ) : ℕ := up (massWord k*(Q+deviationWord c k)) Q

private theorem sample_loss : binLoss 1782 1023 = 489485528 := by decide +kernel


private abbrev chunkSize : ℕ := 16

private def lossSegment (c pos : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => lossSegment c pos n + binLoss c (pos+n)

private def lossChunks (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => lossChunks c n + lossSegment c (chunkSize*n) chunkSize

private theorem segment_eq (c pos n : ℕ) :
    lossSegment c pos n = ∑ k ∈ range n, binLoss c (pos+k) := by
  induction n with
  | zero => simp [lossSegment]
  | succ n ih => rw [lossSegment, sum_range_succ, ih]

private theorem chunks_eq (c n : ℕ) :
    lossChunks c n = ∑ k ∈ range (chunkSize*n), binLoss c k := by
  induction n with
  | zero => simp [lossChunks]
  | succ n ih =>
    rw [lossChunks, ih, segment_eq, Nat.mul_succ, sum_range_add]

private theorem appendVerified {n next prior added result : ℕ}
    (before : lossChunks 1782 n = prior)
    (chunk : lossSegment 1782 (chunkSize*n) chunkSize = added)
    (index : next = n+1) (amount : prior+added = result) :
    lossChunks 1782 next = result := by
  rw [index,lossChunks,before,chunk,amount]

private def proposeLoss (bytes : ByteArray) (k : ℕ) : ℕ :=
  let rank := (1782-1)*eta (bin k).2.1/U
  up (massWord k*(Q+readWord bytes (levels+rank))) Q

/-- Generate bounded numerical proposals from the raw data. The kernel
reduces each new 16-bin chunk to its proposed sum when checking the
certificate term. The previous subtotal is received as a theorem. -/
elab "certifyFirstArchiveLoss%" : command => liftTermElabM do
  let bytes ← readArchive (← getFileName)
  let ns ← getCurrNamespace
  let mut total := 0
  let mut before ← mkEqRefl (mkRawNatLit 0)
  for i in [:64] do
    let added := (List.range chunkSize).foldl (fun a j => a+proposeLoss bytes (chunkSize*i+j)) 0
    let next := i+1
    let result := total+added
    let name := ns ++ Name.mkSimple s!"firstLossThrough{next}"
    let type ← mkEq (mkApp2 (mkConst ``lossChunks) (mkRawNatLit 1782) (mkRawNatLit next))
      (mkRawNatLit result)
    let check ← mkEqRefl (mkRawNatLit added)
    let index ← mkEqRefl (mkRawNatLit next)
    let sum ← mkEqRefl (mkRawNatLit result)
    let proof := mkAppN (mkConst ``appendVerified)
      #[mkRawNatLit i, mkRawNatLit next, mkRawNatLit total, mkRawNatLit added, mkRawNatLit result,
        before, check, index, sum]
    addDecl (.thmDecl {name, type, value := proof, levelParams := []})
    total := result
    before := mkConst name

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
certifyFirstArchiveLoss%

/-- Exact integer numerator of the first A10 row with the supplied
checkpoint values read at the leftmost rank of each range. -/
theorem first_row_numerator :
    TailEarlyRows.rowNumerator (baseWord 1782) massWord (deviationWord 1782) = 1704298485467 := by
  have loss : (∑ k ∈ range 1024, binLoss 1782 k) = 248480661181031 := by
    have eq := (chunks_eq 1782 64).symm.trans firstLossThrough64
    simpa only [show chunkSize*64 = 1024 by decide] using eq
  have gain : (Q-baseWord 1782)*112/125 = 250184959666498 := by decide +kernel
  change ((((Q-baseWord 1782)*112/125 : ℕ):ℤ) -
    ∑ k ∈ range 1024, ((binLoss 1782 k:ℕ):ℤ)) = _
  rw [← Nat.cast_sum, loss, gain]
  decide

private def Adjacent (f : ℕ → ℕ) (a b : ℕ) : Prop :=
  ∀ i, a ≤ i → i < b → f (i+1) ≤ f i

private def adjacentCheck (f : ℕ → ℕ) (a width : ℕ) : Bool :=
  (List.range width).all (fun k => decide (f (a+k+1) ≤ f (a+k)))

private theorem adjacent_empty (f : ℕ → ℕ) (a : ℕ) : Adjacent f a a := by
  intro i hlo hhi
  omega

private theorem adjacent_append {f : ℕ → ℕ} {left start count finish : ℕ}
    (previous : Adjacent f left start)
    (check : adjacentCheck f start count = true) (size : finish = start+count) :
    Adjacent f left finish := by
  intro i hl hi
  by_cases h : i < start
  · exact previous i hl h
  · have kn : i-start < count := by omega
    have k := List.all_eq_true.mp check (i-start) (List.mem_range.mpr kn)
    rw [show start+(i-start)=i by omega] at k
    exact of_decide_eq_true k

/-- The two imported slices are checked word by word in contiguous
groups of sixteen comparisons. Each previous group is a theorem. -/
elab "certifyArchiveOrder%" : command => liftTermElabM do
  let ns ← getCurrNamespace
  for side in [:2] do
    let f : Expr := if side == 0 then Lean.mkConst ``lowerWord else Lean.mkConst ``upperWord
    let beginAt := if side == 0 then lowerStart else upperStart
    let last := if side == 0 then lowerEnd-1 else upperEnd-1
    let mut start := beginAt
    let mut previous := mkApp2 (mkConst ``adjacent_empty) f (mkRawNatLit beginAt)
    for _ in [:((last-beginAt+15)/16)] do
      let amount := min 16 (last-start)
      let finish := start+amount
      let name := ns ++ Name.mkSimple s!"orderSide{side}Through{finish}"
      let type := mkApp3 (mkConst ``Adjacent) f (mkRawNatLit beginAt) (mkRawNatLit finish)
      let check ← mkEqRefl (mkConst ``Bool.true)
      let size ← mkEqRefl (mkRawNatLit finish)
      let proof := mkAppN (mkConst ``adjacent_append)
        #[f,mkRawNatLit beginAt,mkRawNatLit start,mkRawNatLit amount,mkRawNatLit finish,
          previous,check,size]
      addDecl (.thmDecl {name, type, value := proof, levelParams := []})
      previous := mkConst name
      start := finish

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
certifyArchiveOrder%

private theorem antitone_from_adjacent {f : ℕ → ℕ} {a b : ℕ} (hs : Adjacent f a b)
    {i j : ℕ} (ha : a ≤ i) (hi : i ≤ j) (hb : j ≤ b) : f j ≤ f i := by
  induction j, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    have step := hs j (ha.trans hj) (by omega)
    exact step.trans (ih (by omega))

/-- The lower deviation slice is decreasing, as checked from the raw words. -/
theorem lower_decreases {i j : ℕ} (ha : 7899 ≤ i) (hij : i ≤ j) (hb : j ≤ 7926) :
    lowerWord j ≤ lowerWord i :=
  antitone_from_adjacent orderSide0Through7926 ha hij hb

/-- The upper deviation slice is decreasing, as checked from the raw words. -/
theorem upper_decreases {i j : ℕ} (ha : 214 ≤ i) (hij : i ≤ j) (hb : j ≤ 6139) :
    upperWord j ≤ upperWord i :=
  antitone_from_adjacent orderSide1Through6139 ha hij hb

private theorem endpoints (k : ℕ) :
    U ≤ (bin k).1 ∧ (bin k).1 ≤ (bin k).2.1 ∧ (bin k).2.1 ≤ V := by
  let a := if k<512 then U else τ
  let b := if k<512 then τ else V
  let w := (b-a)/512
  let l := a+(k%512)*w
  have alo : U ≤ a := by dsimp [a]; split <;> decide
  have ab : a ≤ b := by by_cases h : k<512 <;> simp only [a,b,h,↓reduceIte] <;> decide
  have bhi : b ≤ V := by dsimp [b]; split <;> decide
  have cell : k%512+1 ≤ 512 := Nat.mod_lt _ (by decide)
  have r : l+w ≤ b := calc
    _ = a+(k%512+1)*w := by dsimp [l]; rw [Nat.add_mul, one_mul, Nat.add_assoc]
    _ ≤ a+512*w := Nat.add_le_add_left (Nat.mul_le_mul_right w cell) a
    _ ≤ a+(b-a) := by rw [Nat.mul_comm 512]; exact Nat.add_le_add_left (Nat.div_mul_le_self _ _) a
    _ = b := Nat.add_sub_of_le ab
  change U ≤ l ∧ l ≤ l+w ∧ l+w ≤ V
  exact ⟨alo.trans (Nat.le_add_right _ _), Nat.le_add_right _ _, r.trans bhi⟩

private theorem eta_antitone : Antitone eta := by
  intro a b h
  exact min_le_min (Nat.sub_le_sub_left h _) (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left h _))

private theorem lower_ranks {c : ℕ} (lo : 1782 ≤ c) (hi : c ≤ 1787) :
    7899 ≤ (c-1)*G/U ∧ (c-1)*G/U ≤ c*G/U ∧ c*G/U ≤ 7926 := by
  constructor
  · exact (by decide : 7899 ≤ (1782-1)*G/U).trans
      (Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right lo 1)))
  exact ⟨Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.sub_le _ _)),
    (Nat.div_le_div_right (Nat.mul_le_mul_right _ hi)).trans (by decide)⟩

private theorem upper_ranks {c : ℕ} (lo : 1782 ≤ c) (hi : c ≤ 1787) (k : ℕ) :
    214 ≤ (c-1)*eta (bin k).2.1/U ∧
    (c-1)*eta (bin k).2.1/U ≤ c*eta (bin k).1/U ∧
    c*eta (bin k).1/U ≤ 6139 := by
  obtain ⟨hl,hlr,hr⟩ := endpoints k
  constructor
  · exact (by decide : 214 ≤ (1782-1)*eta V/U).trans (Nat.div_le_div_right
      (Nat.mul_le_mul (Nat.sub_le_sub_right lo 1) (eta_antitone hr)))
  exact ⟨Nat.div_le_div_right (Nat.mul_le_mul (Nat.sub_le _ _) (eta_antitone hlr)),
    (Nat.div_le_div_right (Nat.mul_le_mul hi (eta_antitone hl))).trans (by decide)⟩

/-- The first archived value is an upper bound on every lower-side word
in the A10 base range for the early row. -/
theorem base_max {c i : ℕ} (lo : 1782 ≤ c) (hi : c ≤ 1787)
    (start : (c-1)*G/U ≤ i) (stop : i ≤ c*G/U) :
    lowerWord i ≤ baseWord c :=
  lower_decreases (lower_ranks lo hi).1 start (stop.trans (lower_ranks lo hi).2.2)

/-- All base ranks used by the six A10 early rows are inside the checked
lower checkpoint slice. -/
theorem base_indices {c i : ℕ} (lo : 1782 ≤ c) (hi : c ≤ 1787)
    (start : (c-1)*G/U ≤ i) (stop : i ≤ c*G/U) :
    7899 ≤ i ∧ i ≤ 7926 :=
  ⟨(lower_ranks lo hi).1.trans start, stop.trans (lower_ranks lo hi).2.2⟩

/-- The first archived value is an upper bound on every upper-side word
in the bin's A10 range for the early row. -/
theorem deviation_max {c : ℕ} (lo : 1782 ≤ c) (hi : c ≤ 1787) (k : ℕ) {i : ℕ}
    (start : (c-1)*eta (bin k).2.1/U ≤ i) (stop : i ≤ c*eta (bin k).1/U) :
    upperWord i ≤ deviationWord c k :=
  upper_decreases (upper_ranks lo hi k).1 start (stop.trans (upper_ranks lo hi k).2.2)

/-- All marked ranks used by the six A10 early rows are inside the checked
upper checkpoint slice. -/
theorem deviation_indices {c : ℕ} (lo : 1782 ≤ c) (hi : c ≤ 1787) (k : ℕ) {i : ℕ}
    (start : (c-1)*eta (bin k).2.1/U ≤ i) (stop : i ≤ c*eta (bin k).1/U) :
    214 ≤ i ∧ i ≤ 6139 :=
  ⟨(upper_ranks lo hi k).1.trans start, stop.trans (upper_ranks lo hi k).2.2⟩

open Real
open scoped Nat

private noncomputable def scale (k : ℕ) : ℝ := (k:ℝ)/denom

/-- The left endpoint of an A10 bin on the normalized logarithmic axis. -/
noncomputable def binLeft (k : ℕ) : ℝ := scale (bin k).1

/-- The right endpoint of an A10 bin on the normalized logarithmic axis. -/
noncomputable def binRight (k : ℕ) : ℝ := scale (bin k).2.1

theorem bin_endpoints (k : ℕ) :
    (31/250:ℝ) ≤ binLeft k ∧ binLeft k ≤ binRight k ∧ binRight k ≤ (125/263:ℝ) := by
  have mono : Monotone scale :=
    fun _ _ h => div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)
  obtain ⟨hl, hlr, hr⟩ := endpoints k
  have u : scale U = 31/250 := by norm_num [scale, U, denom]
  have v : scale V = 125/263 := by norm_num [scale, V, denom]
  exact ⟨u ▸ mono hl, mono hlr, v ▸ mono hr⟩

private theorem bin_adjacent {k : ℕ} (hk : k < 1023) :
    binRight k = binLeft (k+1) := by
  change scale (bin k).2.1 = scale (bin (k+1)).1
  congr 1
  by_cases e : k = 511
  · subst k
    decide
  by_cases h : k < 512
  · have hn : k+1 < 512 := by omega
    simp only [bin, h, hn, ↓reduceIte, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt hn,
      Nat.add_mul, one_mul, Nat.add_assoc]
  · have hn : ¬ k+1 < 512 := by omega
    have a : k%512 = k-512 := by
      rw [Nat.mod_eq_sub_mod (by omega : k ≥ 512), Nat.mod_eq_of_lt (by omega)]
    have b : (k+1)%512 = (k-512)+1 := by
      rw [Nat.mod_eq_sub_mod (by omega : k+1 ≥ 512), Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [bin, h, hn, ↓reduceIte, a, b, Nat.add_mul, one_mul, Nat.add_assoc]

/-- The 1024 archived bins cover the full logarithmic range of marked primes. -/
theorem bin_cover {t : ℝ} (lo : (31/250:ℝ) ≤ t) (hi : t < 125/263) :
    ∃ k < 1024, binLeft k ≤ t ∧ t < binRight k := by
  have first : binLeft 0 = 31/250 := by
    change scale U = _
    norm_num [scale, U, denom]
  have last : binRight 1023 = 125/263 := by
    change scale V = _
    norm_num [scale, V, denom]
  have find (k : ℕ) (hk : k ≤ 1023) (h : t < binRight k) :
      ∃ j ≤ k, binLeft j ≤ t ∧ t < binRight j := by
    induction k with
    | zero => exact ⟨0, le_rfl, first ▸ lo, h⟩
    | succ k ih =>
      by_cases left : t < binRight k
      · obtain ⟨j, hj, hlow, hhigh⟩ := ih (by omega) left
        exact ⟨j, by omega, hlow, hhigh⟩
      · exact ⟨k+1, le_rfl, bin_adjacent (by omega : k<1023) ▸ le_of_not_gt left, h⟩
  obtain ⟨j, hj, hlow, hhigh⟩ := find 1023 le_rfl (last ▸ hi)
  exact ⟨j, by omega, hlow, hhigh⟩

private theorem up_bound (n d : ℕ) (hd : 0 < d) : (n:ℝ)/d ≤ up n d := by
  apply (div_le_iff₀ (by exact_mod_cast hd)).mpr
  have h := (ceilDiv_le_iff_le_mul hd).mp (le_refl (n ⌈/⌉ d))
  exact_mod_cast show n ≤ up n d*d by
    rw [Nat.mul_comm, up, ← Nat.ceilDiv_eq_add_pred_div]
    exact h

/-- The actual A10 bin cap is rounded outward at every integer division. -/
theorem bin_mass_rounding (k : ℕ) :
    (1-(263/125:ℝ)*binLeft k) *
        ((binRight k-binLeft k)/binLeft k+5/((⌊2500*binLeft k⌋₊:ℝ)^3)) ≤
      (massWord k:ℝ)/(Q:ℝ) := by
  let l := (bin k).1
  let r := (bin k).2.1
  let width := r-l
  let f := 2500*l/denom
  let q := Q*263*l/(125*denom)
  let weight := Q-q
  let mass := up (Q*width) l + up (5*Q) (f^3)
  have hmass : massWord k = up (weight*mass) Q := by
    simp only [weight, q, mass, f, width, r, l, massWord, bin, Nat.add_sub_cancel_left]
  have ⟨hl, hlr, hr⟩ := endpoints k
  have lpos : 0 < l := (by decide : 0 < U).trans_le hl
  have fpos : 0 < f := (by decide : 0 < 2500*U/denom).trans_le
    (Nat.div_le_div_right (Nat.mul_le_mul_left 2500 hl))
  have lp : (0:ℝ) < l := by exact_mod_cast lpos
  have dp : (0:ℝ) < denom := by norm_num [denom]
  have Qpos : (0:ℝ) < Q := by norm_num [TailEarlyRows.unit]
  have eqL : binLeft k = (l:ℝ)/denom := rfl
  have eqR : binRight k = (r:ℝ)/denom := rfl
  have width_eq : (binRight k-binLeft k)/binLeft k = (width:ℝ)/l := by
    rw [eqL, eqR]
    dsimp only [width]
    rw [Nat.cast_sub hlr]
    field_simp [dp.ne', lp.ne']
    rfl
  have floor_eq : ⌊2500*binLeft k⌋₊ = f := by
    rw [eqL, ← mul_div_assoc, ← Nat.cast_ofNat, ← Nat.cast_mul, Nat.floor_div_eq_div]
  rw [width_eq, floor_eq, hmass]
  have q_le : q ≤ Q := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_assoc Q]
    exact Nat.mul_le_mul_left Q ((Nat.mul_le_mul_left 263 (hlr.trans hr)).trans
      (by decide : 263*V ≤ 125*denom))
  have q_floor : (q:ℝ) ≤ (Q:ℝ)*263*l/(125*denom) := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast Nat.div_mul_le_self (Q*263*l) (125*denom)
  have W : 1-(263/125:ℝ)*binLeft k ≤ (weight:ℝ)/Q := by
    rw [eqL]
    apply (le_div_iff₀ Qpos).mpr
    change _ ≤ ((Q-q:ℕ):ℝ)
    rw [Nat.cast_sub q_le]
    calc
      _ = (Q:ℝ)-(Q:ℝ)*263*l/(125*denom) := by field_simp [dp.ne']
      _ ≤ _ := sub_le_sub_left q_floor _
  have M : (width:ℝ)/l + 5/(f:ℝ)^3 ≤ (mass:ℝ)/Q := by
    apply (le_div_iff₀ Qpos).mpr
    have a := up_bound (Q*width) l lpos
    have b := up_bound (5*Q) (f^3) (Nat.pow_pos fpos)
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at a b
    simp only [mass, Nat.cast_add]
    calc
      _ = (Q:ℝ)*width/l + 5*Q/(f:ℝ)^3 := by ring
      _ ≤ _ := add_le_add a b
  calc
    _ ≤ ((weight:ℝ)/Q)*((mass:ℝ)/Q) := mul_le_mul W M (by positivity) (by positivity)
    _ ≤ _ := by
      apply (le_div_iff₀ Qpos).mpr
      have h := up_bound (weight*mass) Q (by decide)
      push_cast at h
      calc
        _ = (weight:ℝ)*mass/Q := by field_simp [Qpos.ne']
        _ ≤ _ := h

private theorem floor_window {L h : ℝ} (hL : 0 ≤ L) {a b : ℕ}
    (lower : scale a ≤ h) (upper : h ≤ scale b) :
    let c := TailEarlyRows.cutoffScore L
    (c-1)*a/U ≤ ⌊h*L/(log 2/4)⌋₊ ∧ ⌊h*L/(log 2/4)⌋₊ ≤ c*b/U := by
  dsimp only
  let s := (62/125:ℝ)*L/log 2
  let c := TailEarlyRows.cutoffScore L
  have logp : 0 < log 2 := log_pos (by norm_num)
  have delta : 0 < log 2/4 := by positivity
  have s0 : 0 ≤ s := by dsimp [s]; positivity
  have clo : ((c-1:ℕ):ℝ) ≤ s := by
    by_cases hc : 1 ≤ c
    · rw [Nat.cast_sub hc, Nat.cast_one]
      have ceil := Nat.ceil_lt_add_one s0
      change (c:ℝ) < s+1 at ceil
      linarith only [ceil]
    · have eq : c-1=0 := by omega
      rwa [eq, Nat.cast_zero]
  have chi : s ≤ (c:ℝ) := Nat.le_ceil _
  have rescale (k : ℕ) : scale k*L/(log 2/4) = s*((k:ℝ)/U) := by
    norm_num [scale, s, denom, U]
    field_simp [logp.ne']
    ring
  have lo : ((((c-1)*a:ℕ):ℝ)/U) ≤ h*L/(log 2/4) := calc
    _ = ((c-1:ℕ):ℝ)*((a:ℝ)/U) := by rw [Nat.cast_mul]; ring
    _ ≤ s*((a:ℝ)/U) := mul_le_mul_of_nonneg_right clo (by positivity)
    _ = scale a*L/(log 2/4) := (rescale a).symm
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right lower hL) delta.le
  have hi : h*L/(log 2/4) ≤ (((c*b:ℕ):ℝ)/U) := calc
    _ ≤ scale b*L/(log 2/4) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right upper hL) delta.le
    _ = s*((b:ℝ)/U) := rescale _
    _ ≤ (c:ℝ)*((b:ℝ)/U) := mul_le_mul_of_nonneg_right chi (by positivity)
    _ = _ := by rw [Nat.cast_mul]; ring
  exact ⟨by simpa only [Nat.floor_div_eq_div] using Nat.floor_mono lo,
    by simpa only [Nat.floor_div_eq_div] using Nat.floor_mono hi⟩

/-- The base sieve rank stays within the early row's integer window. -/
theorem base_window {L : ℝ} (hL : 0 ≤ L) :
    let c := TailEarlyRows.cutoffScore L
    (c-1)*G/U ≤ ⌊(11/20:ℝ)*L/(log 2/4)⌋₊ ∧
    ⌊(11/20:ℝ)*L/(log 2/4)⌋₊ ≤ c*G/U := by
  have g : scale G = 11/20 := by norm_num [scale, denom, G]
  exact floor_window hL g.le g.ge

private theorem scale_eta {i : ℕ} (hi : i ≤ V) :
    scale (eta i) = min (11/20-scale i) (2*(14/29-scale i)) := by
  have hg : i ≤ G := hi.trans (by decide)
  have hb : i ≤ β := hi.trans (by decide)
  change ((min (G-i) (2*(β-i)):ℕ):ℝ)/denom = _
  rw [Nat.cast_min, Nat.cast_sub hg, Nat.cast_mul, Nat.cast_sub hb, Nat.cast_ofNat,
    ← min_div_div_right (by positivity)]
  unfold scale
  rw [sub_div, mul_div_assoc, sub_div]
  norm_num [G, β, denom]

/-- The marked sieve rank stays within the row's integer window for
its logarithmic bin. -/
theorem deviation_window {L t : ℝ} (hL : 0 ≤ L) {k : ℕ}
    (loc : binLeft k ≤ t ∧ t ≤ binRight k) :
    let c := TailEarlyRows.cutoffScore L
    let j := ⌊min (11/20-t) (2*(14/29-t))*L/(log 2/4)⌋₊
    (c-1)*eta (bin k).2.1/U ≤ j ∧ j ≤ c*eta (bin k).1/U := by
  have endpts := endpoints k
  apply floor_window hL
  · rw [scale_eta endpts.2.2]
    exact min_le_min (sub_le_sub_left loc.2 _)
      (mul_le_mul_of_nonneg_left (sub_le_sub_left loc.2 _) (by norm_num))
  · rw [scale_eta (endpts.2.1.trans endpts.2.2)]
    exact min_le_min (sub_le_sub_left loc.1 _)
      (mul_le_mul_of_nonneg_left (sub_le_sub_left loc.1 _) (by norm_num))


private theorem lower_monotone_for_rows {c d : ℕ} (lo : 1782 ≤ c) (hd : c ≤ d)
    (hi : d ≤ 1787) : baseWord d ≤ baseWord c := by
  have firstRank := (lower_ranks lo (hd.trans hi)).1
  have lastRank := (lower_ranks (lo.trans hd) hi).2
  have ranked : (c-1)*G/U ≤ (d-1)*G/U :=
    Nat.div_le_div_right (Nat.mul_le_mul_right G (Nat.sub_le_sub_right hd 1))
  exact lower_decreases firstRank ranked (lastRank.1.trans lastRank.2)

private theorem upper_monotone_for_rows {c d : ℕ} (lo : 1782 ≤ c) (hd : c ≤ d)
    (hi : d ≤ 1787) (k : ℕ) : deviationWord d k ≤ deviationWord c k := by
  have firstRank := (upper_ranks lo (hd.trans hi) k).1
  have lastRank := (upper_ranks (lo.trans hd) hi k).2
  have ranked : (c-1)*eta (bin k).2.1/U ≤ (d-1)*eta (bin k).2.1/U :=
    Nat.div_le_div_right (Nat.mul_le_mul_right (eta (bin k).2.1) (Nat.sub_le_sub_right hd 1))
  exact upper_decreases firstRank ranked (lastRank.1.trans lastRank.2)

private theorem numerator_monotone_for_rows {c d : ℕ} (lo : 1782 ≤ c) (hd : c ≤ d) (hi : d ≤ 1787) :
    TailEarlyRows.rowNumerator (baseWord c) massWord (deviationWord c) ≤
      TailEarlyRows.rowNumerator (baseWord d) massWord (deviationWord d) := by
  have gain : (Q-baseWord c)*112/125 ≤ (Q-baseWord d)*112/125 :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (lower_monotone_for_rows lo hd hi) _))
  unfold TailEarlyRows.rowNumerator
  refine sub_le_sub (by exact_mod_cast gain) ?_
  apply sum_le_sum
  intro k _
  change (binLoss d k:ℤ) ≤ (binLoss c k:ℤ)
  have h := Nat.mul_le_mul_left (massWord k) (Nat.add_le_add_left (upper_monotone_for_rows lo hd hi k) Q)
  have hl : binLoss d k ≤ binLoss c k := Nat.div_le_div_right
    (Nat.sub_le_sub_right (Nat.add_le_add_right h Q) 1)
  exact_mod_cast hl

/-- The first row gives a certified minimum for all six early archived rows. -/
theorem early_numerator_bound {c : ℕ} (lo : 1782 ≤ c) (hi : c ≤ 1787) :
    1704298485467 ≤ TailEarlyRows.rowNumerator (baseWord c) massWord (deviationWord c) :=
  (le_of_eq first_row_numerator.symm).trans (numerator_monotone_for_rows le_rfl lo hi)

/-- For each early score, the A10 model floor follows with archive-backed
integer data. The physical dominance of the checkpoint remains an input. -/
theorem early_model_floor {c : ℕ} (lo : 1782 ≤ c) (hi : c ≤ 1787)
    {model actualBase : ℝ} {actualMass actualDeviation : ℕ → ℝ}
    (baseUpper : actualBase ≤ (baseWord c:ℝ)/(Q:ℝ))
    (massBounds : ∀ k < 1024, 0 ≤ actualMass k ∧ actualMass k ≤ (massWord k:ℝ)/(Q:ℝ))
    (deviationBounds : ∀ k < 1024,
      0 ≤ actualDeviation k ∧ actualDeviation k ≤ (deviationWord c k:ℝ)/(Q:ℝ))
    (modelBound : (112/125)*(1-actualBase) -
      ∑ k ∈ range 1024, actualMass k*(1+actualDeviation k) ≤ model) :
    0.00605 < model := by
  have hbase : baseWord 1782 ≤ Q := by decide +kernel
  exact TailEarlyRows.model_floor ((lower_monotone_for_rows le_rfl lo hi).trans hbase)
    massWord (deviationWord c) (early_numerator_bound lo hi) baseUpper massBounds deviationBounds modelBound

end OppermannP2.TailEarlyArchive
