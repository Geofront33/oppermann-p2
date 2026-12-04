module

public import LegendreP2.FiniteRow

@[expose] public section

set_option maxRecDepth 12000

namespace LegendreP2.FiniteSieve

/-- For odd primes the exact integer immediately above log₂(p¹²⁸) is a
valid score. The prime 2 lies exactly on its grid point. -/
def primeScore (p : ℕ) := if p=2 then 128 else smallScore p+1

private theorem primeScore_spec (p : ℕ) : 0<primeScore p ∧ p^128 ≤ 2^(primeScore p) := by
  by_cases hp : p=2
  · simp [primeScore,hp]
  · exact ⟨by simp [primeScore,hp],by simpa [primeScore,hp,smallScore] using (Nat.lt_log2_self (n:=p^128)).le⟩

def pushPrime (p : ℕ) : Bins → Bins
  | [] => [(primeScore p,[p])]
  | (v,ps)::bs => if primeScore p=v then (v,p::ps)::bs else (primeScore p,[p])::(v,ps)::bs

def layout : List ℕ → Bins
  | [] => []
  | p::ps => pushPrime p (layout ps)

private theorem flatten_push (p : ℕ) (bs : Bins) :
    (pushPrime p bs).flatMap Prod.snd = p::(bs.flatMap Prod.snd) := by
  rcases bs with _|⟨⟨v,ps⟩,bs⟩
  · simp [pushPrime]
  · by_cases h : primeScore p=v <;> simp [pushPrime,h]

private theorem flatten_layout (ps : List ℕ) : (layout ps).flatMap Prod.snd = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [layout,flatten_push,ih]

private def Good (bs : Bins) := ∀ c∈bs, 0<c.1 ∧ ∀ p∈c.2, p.Prime ∧ p^128 ≤ 2^c.1

private theorem push_good (p : ℕ) (prime : p.Prime) (bs : Bins) (good : Good bs) :
    Good (pushPrime p bs) := by
  have hp := primeScore_spec p
  have own : 0<primeScore p ∧ ∀ x∈[p], x.Prime ∧ x^128 ≤ 2^(primeScore p) := by
    simp [prime,hp.1,hp.2]
  rcases bs with _|⟨⟨v,ps⟩,bs⟩
  · simpa [Good,pushPrime] using own
  · by_cases hs : primeScore p=v
    · have old := good (v,ps) (List.mem_cons_self ..)
      intro c hc
      simp only [pushPrime,hs,if_true,List.mem_cons] at hc
      rcases hc with eq|mem
      · subst c
        refine ⟨old.1,?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with eq|mem
        · subst q; exact ⟨prime,hs ▸ hp.2⟩
        · exact old.2 q mem
      · exact good c (List.mem_cons_of_mem _ mem)
    · intro c hc
      simp only [pushPrime,hs,if_false,List.mem_cons] at hc
      rcases hc with eq|mem
      · subst c; exact own
      · exact good c (List.mem_cons.mpr mem)

private theorem layout_good (ps : List ℕ) (hs : ∀ p∈ps, p.Prime) : Good (layout ps) := by
  induction ps with
  | nil => simp [Good,layout]
  | cons p ps ih =>
    exact push_good p (hs p (List.mem_cons_self ..)) _ (ih (fun q h => hs q (List.mem_cons_of_mem _ h)))

def primeList (z : ℕ) := ((List.range z).filter fun p => decide p.Prime).reverse
def autoBins (z : ℕ) := layout (primeList z)

private theorem list_spec (z p : ℕ) : p∈primeList z ↔ p<z ∧ p.Prime := by simp [primeList]
private theorem auto_complete (z : ℕ) : contents (autoBins z)=z.primesBelow := by
  ext p; simp [contents,autoBins,flatten_layout,list_spec,Nat.mem_primesBelow]

theorem auto_sound {e n : ℕ} (z : ℕ) (he : 4096≤e) (hl : 2^e≤(n+1)^128) :
    Sound Grid.Q n (e+127+512) z.primesBelow (row e (autoBins z)) := by
  rw [←auto_complete]
  apply row_sound e n _ he hl
  · rw [autoBins,flatten_layout,primeList,List.nodup_reverse]
    exact List.Nodup.filter _ List.nodup_range
  · exact layout_good (primeList z) (fun p hp => ((list_spec z p).mp hp).2)

/-- Reconstruct all sieve blocks from the cutoff and compare the single
computed integer. No prime coverage or coefficient enclosure is a premise. -/
theorem auto_of_net {C : ℝ} (hd : Cutpoints.Dusart56 C) {e n z : ℕ}
    (he : 4096≤e) (hz : 2≤z) (zmax : z≤2^22)
    (hl : 2^e ≤ (n+1)^128) (hu : (n+1)^128 ≤ 2^(e+8))
    (checked : 0<net e z (autoBins z)) : InSquare n := by
  apply inSquare_of_net hd (autoBins z) he hz zmax hl hu (auto_complete z) _ _ checked
  · rw [autoBins,flatten_layout,primeList,List.nodup_reverse]
    exact List.Nodup.filter _ List.nodup_range
  · exact layout_good (primeList z) (fun p hp => ((list_spec z p).mp hp).2)

def exponent (e : ℕ) := if e<9600 then min 17 (max 8 ((225*e+64000)/128000))
  else if e<9752 then 17 else if e<10400 then 18 else 19
def passed (e : ℕ) : Bool :=
  let z := 2^(exponent e)
  decide (0<net e z (autoBins z))
def allPassed := (List.range 854).all (fun i => passed (4096+8*i))

private theorem exponent_range (e : ℕ) : 8≤exponent e ∧ exponent e≤19 := by
  unfold exponent; split_ifs <;> omega

set_option exponentiation.threshold 12000 in
/-- The 854-row assertion with an entirely specified executable numerical
hypothesis. Both endpoints of the entire range are included. -/
theorem all_bands_of_check {C : ℝ} (hd : Cutpoints.Dusart56 C) (checked : allPassed=true)
    {n : ℕ} (hlo : 2^4096≤(n+1)^128) (hhi : (n+1)^128≤2^10928) : InSquare n := by
  let X := (n+1)^128
  have nz : X≠0 := pow_ne_zero _ (Nat.succ_ne_zero n)
  let L := X.log2
  have hl : 4096≤L := (Nat.le_log2 nz).mpr hlo
  let i := min 853 ((L-4096)/8)
  let e := 4096+8*i
  have hi : i<854 := by dsimp [i]; omega
  have he : 4096≤e := by dsimp [e]; omega
  have el : e≤L := by dsimp [e,i]; omega
  have upper : X≤2^(e+8) := by
    by_cases near : 853 ≤ (L-4096)/8
    · have ee : e+8=10928 := by dsimp [e,i]; omega
      rw [ee]; exact hhi
    · apply (Nat.lt_log2_self (n:=X)).le.trans
      apply Nat.pow_le_pow_right (by decide)
      dsimp only [e,i]; change L+1 ≤ _; omega
  have ok := List.all_eq_true.mp checked i (List.mem_range.mpr hi)
  have zlo : 2≤2^(exponent e) := (Nat.pow_le_pow_right (n:=2) (by decide) (show 1≤exponent e by have := exponent_range e; omega))
  have zhi : 2^(exponent e)≤2^22 := Nat.pow_le_pow_right (by decide) (by have := exponent_range e; omega)
  exact auto_of_net hd he zlo zhi ((Nat.le_log2 nz).mp el) upper (of_decide_eq_true ok)

end LegendreP2.FiniteSieve
