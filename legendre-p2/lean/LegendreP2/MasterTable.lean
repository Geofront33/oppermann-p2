module

public import LegendreP2.ReciprocalMarks

@[expose] public section

namespace LegendreP2.FiniteSieve

private theorem layout_key (ps : List ℕ) : ∀ b∈layout ps, ∃ p∈ps, primeScore p=b.1 := by
  induction ps with
  | nil => simp [layout]
  | cons p ps ih =>
    intro b hb
    change b∈pushPrime p (layout ps) at hb
    cases he : layout ps with
    | nil =>
      simp only [he,pushPrime,List.mem_singleton] at hb
      subst b; exact ⟨p,List.mem_cons_self ..,rfl⟩
    | cons c cs =>
      obtain ⟨k,qs⟩ := c
      rw [he,pushPrime] at hb
      split_ifs at hb with h
      · rcases List.mem_cons.mp hb with eq|mem
        · subst b; exact ⟨p,List.mem_cons_self ..,h⟩
        · obtain ⟨q,hq,eq⟩ := ih b (he ▸ List.mem_cons_of_mem _ mem)
          exact ⟨q,List.mem_cons_of_mem _ hq,eq⟩
      · rcases List.mem_cons.mp hb with eq|mem
        · subst b; exact ⟨p,List.mem_cons_self ..,rfl⟩
        · obtain ⟨q,hq,eq⟩ := ih b (he ▸ mem)
          exact ⟨q,List.mem_cons_of_mem _ hq,eq⟩

private theorem push_across (p : ℕ) (xs ys : Bins) (fresh : ∀ b∈ys,primeScore p≠b.1) :
    pushPrime p (xs++ys)=pushPrime p xs ++ ys := by
  rcases xs with _|⟨⟨v,ps⟩,bs⟩
  · rcases ys with _|⟨⟨v,ps⟩,bs⟩
    · rfl
    · simp [pushPrime,fresh _ (List.mem_cons_self ..)]
  · by_cases h : primeScore p=v <;> simp [pushPrime,h]

private theorem layout_across (xs ys : List ℕ) (sep : ∀ p∈xs,∀ q∈ys,primeScore p≠primeScore q) :
    layout (xs++ys)=layout xs++layout ys := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    change pushPrime p (layout (ps++ys)) = pushPrime p (layout ps) ++ layout ys
    rw [ih (fun r hr => sep r (List.mem_cons_of_mem _ hr))]
    apply push_across
    intro b hb
    obtain ⟨q,hq,eq⟩ := layout_key ys b hb
    rw [←eq]
    exact sep p (List.mem_cons_self ..) q hq

/-- Powers of two split the score partition exactly. The small-cutoff bins
form a whole suffix in reverse processing order, even at a boundary score. -/
theorem bins_suffix (k z : ℕ) (hk : 2≤k) (hz : 2^k≤z) :
    ∃ xs, autoBins z = xs ++ autoBins (2^k) := by
  let rest := (((List.range (z-2^k)).map ((2^k)+·)).filter (fun p => decide p.Prime)).reverse
  have source : primeList z = rest ++ primeList (2^k) := by
    unfold primeList
    conv_lhs => rw [show z=2^k+(z-2^k) by omega,List.range_add]
    rw [List.filter_append,List.reverse_append]
  refine ⟨layout rest,?_⟩
  unfold autoBins
  rw [source]
  apply layout_across
  intro p hp q hq
  have pbig : 2^k≤p := by
    have : p ∈ (List.range (z-2^k)).map ((2^k)+·) := (List.mem_filter.mp (List.mem_reverse.mp hp)).1
    obtain ⟨v,_,eq⟩ := List.mem_map.mp this
    omega
  have qprop : q < 2^k ∧ q.Prime := by simpa [primeList] using hq
  have pk : 4≤2^k := Nat.pow_le_pow_right (by decide : 0<2) hk
  have pr : k*128≤smallScore p := by
    apply (Nat.le_log2 (pow_ne_zero 128 (by omega : p≠0))).mpr
    rw [pow_mul]
    exact Nat.pow_le_pow_left pbig _
  have qr : smallScore q<k*128 := by
    apply (Nat.log2_lt (pow_ne_zero 128 qprop.2.ne_zero)).mpr
    rw [pow_mul]
    exact Nat.pow_lt_pow_left qprop.1 (by decide)
  have hr : primeScore q≤k*128 := by
    unfold primeScore
    split_ifs <;> omega
  rw [show primeScore p=smallScore p+1 by simp [primeScore,show p≠2 by omega]]
  omega

def runStages (Q top : ℕ) (x : ℕ→ℕ) : Bins → Table × List Table
  | [] => (seed Q x,[seed Q x])
  | (v,ps)::bs =>
    let (t,ts) := runStages Q top x bs
    let t' := step Q top (fromPrimes Q top v ps) t
    (t',t'::ts)

private theorem stages_first (Q top : ℕ) (x : ℕ→ℕ) (bs : Bins) : (runStages Q top x bs).1=run Q top x bs := by
  induction bs with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨v,ps⟩
    simp only [runStages,run,ih]

private theorem stage_at (Q top : ℕ) (x : ℕ→ℕ) (xs ys : Bins) (d : Table) :
    (runStages Q top x (xs++ys)).2.getD xs.length d = run Q top x ys := by
  induction xs with
  | nil =>
    cases ys with
    | nil => rfl
    | cons c cs =>
      rcases c with ⟨v,ps⟩
      simp [runStages,run,stages_first]
  | cons c cs ih =>
    rcases c with ⟨v,ps⟩
    simpa [runStages] using ih

private theorem snapshot (e : ℕ) (src xs ys : Bins) (eqn : src=xs++ys) :
    (runStages Grid.Q (e+127+512) (fun s => Grid.upper ((s:ℤ)-(e+127:ℕ))) src).2.getD
      (src.length-ys.length) ⟨fun _ => 0,fun _ => 0⟩ = row e ys := by
  subst src
  rw [List.length_append,Nat.add_sub_cancel_right,stage_at]
  rfl

private theorem translated_snapshot (e E : ℕ) (le : e≤E) (bs : Bins) (t : Table) (ht : t=row E bs) :
    shiftTable (E-e) t=row e bs := by
  rw [ht, row_eq_shift e (E-e) bs,show e+(E-e)=E by omega]

def traceFor (E : ℕ) (src : Bins) :=
  (runStages Grid.Q (E+127+512) (fun s => Grid.upper ((s:ℤ)-(E+127:ℕ))) src).2

def traceView (E e : ℕ) (src ys : Bins) (ts : List Table) :=
  shiftTable (E-e) (ts.getD (src.length-ys.length) ⟨fun _ => 0,fun _ => 0⟩)

private theorem traceView_eq (E e : ℕ) (src xs ys : Bins) (hl : e≤E) (h : src=xs++ys) :
    traceView E e src ys (traceFor E src) = row e ys :=
  translated_snapshot e E hl ys _ (snapshot E src xs ys h)

abbrev masterBins := autoBins (2^19)
abbrev masterStages := traceFor 10920 masterBins
abbrev masterRow (k : ℕ) (ts : List Table) :=
  traceView 10920 (lastExponent k) masterBins (autoBins (2^k)) ts

private theorem endpoint_bound : ∀ j : Fin 12, lastExponent (8+j.val)≤10920 := by decide +kernel

set_option maxHeartbeats 30000 in
theorem masterRow_eq (j : Fin 12) :
    masterRow (8+j.val) masterStages = row (lastExponent (8+j.val)) (autoBins (2^(8+j.val))) := by
  let k:=8+j.val
  have kle : k≤19 := by dsimp [k]; omega
  obtain ⟨xs,h⟩ := bins_suffix k (2^19) (by dsimp [k]; omega) (Nat.pow_le_pow_right (by decide) kle)
  exact traceView_eq 10920 (lastExponent k) masterBins xs (autoBins (2^k)) (endpoint_bound j) h

/-- All 854 readouts now share the intermediate states of one sieve trace. -/
def masterPass : Bool :=
  let scored := scoreList (CompletePrimes.primeList CompletePrimes.limit)
  let ts := masterStages
  (List.range 12).all fun j =>
    let k:=8+j
    groupChecked k (2^70) (masterRow k ts) (reciprocalBins (2^70) (2^k) scored)

set_option maxHeartbeats 30000 in
theorem masterPass_sound (checked : masterPass=true) : reciprocalPass=true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.all_eq_true.mp checked j hj
  have eq := masterRow_eq ⟨j,List.mem_range.mp hj⟩
  change groupChecked _ _ (masterRow (8+j) masterStages) _ = true at h
  rw [eq] at h
  exact h

set_option exponentiation.threshold 12000 in
theorem all_bands_of_master {C : ℝ} (hd : Cutpoints.Dusart56 C) (checked : masterPass=true)
    {n : ℕ} (lo : 2^4096≤(n+1)^128) (hi : (n+1)^128≤2^10928) : InSquare n :=
  all_bands_of_reciprocals hd (masterPass_sound checked) lo hi

end LegendreP2.FiniteSieve
