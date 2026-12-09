import RebasedOrdinary
import CoupledStoppedReplay

/-! The existing one- and two-layer inequalities work at any extended
reference height. The cap on available ordinary coefficients is independent
of the physical address limit. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebased

open Finset LegendreP2 LegendreP2.Joint
open FiniteSieve (Group Table addterm sign)
open BlockSieve (divisor)
open Greaves (GroupCertificate)
open HalfJoint
open CoupledSingleton (Frame anchor signed_linear_minorant signed_quadratic_majorant
  lowerWord lowerWord_sound affineWord affineWord_sound affineCorrection_sound
  capCarry cap_fallback_sound negative_fallback_sound signed_decreasing)

noncomputable section

theorem Cell.later {reference lower d s t : ℕ} {P : Finset ℕ}
    (cell : Cell reference lower P d s) (order : s≤t) (live : t≤reference+511) :
    Cell reference lower P d t :=
  ⟨cell.modulus_pos,live,cell.starts.trans order,
    cell.score.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right order _)),cell.coprime⟩

def markedWord (Q reference s : ℕ) (center b : ℤ) (g : Group) (up : Bool)
    (fallback : ℤ) (read : Bool→ℕ→ℤ→ℤ) : ℤ :=
  let a := anchor center s
  if up then
    if 2≤g.size ∧ s+2*g.score≤reference+511 then
      min fallback (price Q 1 g (read true s a) (read false (s+g.score) (a-b))
        (read true (s+2*g.score) (affineWord a b)))
    else fallback
  else
    if 1≤g.size ∧ s+g.score≤reference+511 then
      min fallback (read false s a + addterm Q g (read true (s+g.score) (lowerWord a b)) 1)
    else fallback

private theorem markedWord_sound {Q n A reference lower d s cap : ℕ}
    {base P B : Finset ℕ} {g : Group} {center b : ℤ} (b0 : 0≤b) {w : ℕ→ℝ}
    (hQ : 0<Q) (cert : GroupCertificate Q cap B g 1) (rank : 2*g.score≤cap)
    (dis : Disjoint (base∪P) B) (primes : ∀ p∈base∪P,p.Prime)
    (oldWeights : ∀ p∈P,0≤w p) (newWeights : ∀ p∈B,w p=b)
    (cell : Cell reference lower ((base∪P)∪B) d s) (up : Bool) (fallback : ℤ)
    (read : Bool→ℕ→ℤ→ℤ)
    (stored : ∀ {e t}, Cell reference lower (base∪P) e t → ∀ u (r : ℤ),
      signed Q n A e (jointWeight n A base P w r) u ≤ read u t r)
    (basic : signed Q n A d (jointWeight n A base (P∪B) w (anchor center s)) up ≤ fallback) :
    signed Q n A d (jointWeight n A base (P∪B) w (anchor center s)) up ≤
      markedWord Q reference s center b g up fallback read := by
  cases up
  · simp only [markedWord,Bool.false_eq_true,ite_false]
    split
    next visible =>
      rw [Int.cast_min]
      refine le_min basic ?_
      have ⟨r0,one,more⟩ := lowerWord_sound (anchor center s) b
      apply signed_linear_minorant w (dis.mono_left subset_union_right) oldWeights newWeights
        r0 one more cert hQ (by omega) (fun p hp => cell.coprime p (mem_union_right _ hp))
        (stored cell.previous false _)
      intro U subset
      have child := cell.previous.product dis primes cert subset (by simpa only [Nat.one_mul] using visible.2)
      simpa only [Nat.one_mul] using stored child true _
    next => exact basic
  · simp only [markedWord,ite_true]
    split
    next visible =>
      rw [Int.cast_min]
      refine le_min basic ?_
      have two (k : ℕ) (hk : 2≤k) :
          (k:ℝ)*((anchor center s:ℝ)-b)-anchor center s ≤
            (k.choose 2:ℝ)*(affineWord (anchor center s) b:ℝ) :=
        (affineCorrection_sound (by exact_mod_cast b0) k hk).trans
          (mul_le_mul_of_nonneg_left (affineWord_sound (anchor center s) b) (by positivity))
      apply signed_quadratic_majorant w (dis.mono_left subset_union_right) oldWeights newWeights
        two cert hQ rank (fun p hp => cell.coprime p (mem_union_right _ hp)) (stored cell.previous true _)
      · intro U subset
        have child := cell.previous.product dis primes cert subset (by omega : s+1*g.score≤reference+511)
        simpa only [Nat.one_mul,Int.cast_sub] using stored child false (anchor center s-b)
      · intro U subset
        exact stored (cell.previous.product dis primes cert subset visible.2) true _
    next => exact basic

def markedSound (f : Frame) (kept : ℕ→Prop) (Q n A reference lower : ℕ) (center cap : ℤ)
    (base P : Finset ℕ) (w : ℕ→ℝ) : Prop :=
  ∀ {d s}, Cell reference lower (base∪P) d s →
    (hardMass Q n A d (base∪P) ≤ f.hard.pos s ∧ -hardMass Q n A d (base∪P) ≤ f.hard.neg s) ∧
    signed Q n A d (jointWeight n A base P w cap) true ≤ f.atCap s ∧
      ∀ u, kept s → signed Q n A d (jointWeight n A base P w (anchor center s)) u ≤ f.mark.atSign u s

def kept32 (reference s : ℕ) : Prop := s % 32=0 ∨ s=reference+511

def round32 (reference s : ℕ) : ℕ := min (reference+511) (32*((s+31)/32))

theorem round32_valid (reference s : ℕ) (live : s≤reference+511) :
    s≤round32 reference s ∧ round32 reference s≤reference+511 ∧
      kept32 reference (round32 reference s) := by
  unfold round32 kept32
  by_cases inside : 32*((s+31)/32)≤reference+511
  · rw [min_eq_right inside]
    exact ⟨by omega,inside,Or.inl (by omega)⟩
  · rw [min_eq_left (le_of_not_ge inside)]
    exact ⟨live,le_rfl,Or.inr rfl⟩

theorem read_sound {Q n A reference lower d s : ℕ} {base P : Finset ℕ} {w : ℕ→ℝ} {f : Frame}
    {center cap : ℤ} {kept : ℕ→Prop} {round : ℕ→ℕ}
    (valid : ∀ s≤reference+511, s≤round s ∧ round s≤reference+511 ∧ kept (round s))
    (cap0 : 0≤cap) (weights : ∀ p∈P,0≤w p ∧ w p≤cap)
    (known : markedSound f kept Q n A reference lower center cap base P w)
    (cell : Cell reference lower (base∪P) d s) (u : Bool) (target : ℤ) :
    signed Q n A d (jointWeight n A base P w target) u ≤ f.read round center cap u s target := by
  obtain ⟨⟨pos,neg⟩,atCap,_⟩ := known cell
  obtain ⟨later,fits,present⟩ := valid s cell.live
  rw [Frame.read,Int.cast_min]
  refine le_min (signed_at_translated_word w u
    ((known (cell.later later fits)).2.2 u present) pos neg) ?_
  cases u
  · exact negative_fallback_sound cap0 weights pos neg
  · exact cap_fallback_sound atCap pos neg

def advance (f : Frame) (Q reference cap : ℕ) (center prev b : ℤ) (g : Group) : Frame :=
  let nextHard := cappedStep Q reference cap g f.hard
  let nextCap (s : ℕ) := f.atCap s+(b-prev)*f.hard.pos s
  let upper (s : ℕ) := markedWord Q reference s center b g true
    (nextCap s+linear (anchor center s-b) (nextHard.pos s) (nextHard.neg s))
    (f.read (round32 reference) center prev)
  let negative (s : ℕ) := markedWord Q reference s center b g false
    (linear (-anchor center s) (nextHard.pos s) (nextHard.neg s))
    (f.read (round32 reference) center prev)
  Frame.retain f ⟨nextHard,⟨upper,negative⟩,nextCap⟩ center b

theorem advance_sound {Q n A reference lower cap : ℕ} {base P B : Finset ℕ} {g : Group}
    {w : ℕ→ℝ} {f : Frame} {center prev b : ℤ}
    (hQ : 0<Q) (prev0 : 0≤prev) (capStep : prev≤b)
    (cert : GroupCertificate Q cap B g 1) (rank : 2*g.score≤cap)
    (dis : Disjoint (base∪P) B) (primes : ∀ p∈base∪P,p.Prime)
    (oldWeights : ∀ p∈P,0≤w p ∧ w p≤prev) (mark : ∀ p∈B,w p=b)
    (past : markedSound f (kept32 reference) Q n A reference lower center prev base P w) :
    markedSound (advance f Q reference cap center prev b g) (kept32 reference)
      Q n A reference lower center b base (P∪B) w := by
  intro d s cell
  have outer : Cell reference lower ((base∪P)∪B) d s := by simpa only [union_assoc] using cell
  have hard := capped_step_sound hQ cert dis primes (fun c => (past c).1) outer
  have hp : hardMass Q n A d (base∪(P∪B)) ≤ (cappedStep Q reference cap g f.hard).pos s := by
    simpa only [union_assoc] using hard.1
  have hn : -hardMass Q n A d (base∪(P∪B)) ≤ (cappedStep Q reference cap g f.hard).neg s := by
    simpa only [union_assoc] using hard.2
  have b0 := prev0.trans capStep
  have br : (prev:ℝ)≤b := by exact_mod_cast capStep
  have oldPos (p : ℕ) (member : p∈P) := (oldWeights p member).1
  have both (p : ℕ) (member : p∈P∪B) : 0≤w p ∧ w p≤b := by
    rcases mem_union.mp member with before | fresh
    · exact ⟨oldPos p before,(oldWeights p before).2.trans br⟩
    · rw [mark p fresh]
      exact ⟨by exact_mod_cast b0,le_rfl⟩
  have carry := capCarry w (dis.mono_left subset_union_right) oldPos b0 capStep mark
    (past outer.previous).2.1 (past outer.previous).1.1
  refine ⟨⟨hp,hn⟩,carry,?_⟩
  intro u kept
  have read {e t} (input : Cell reference lower (base∪P) e t) (v : Bool) (r : ℤ) :=
    read_sound (round32_valid reference) prev0 oldWeights past input v r
  cases u
  · simpa only [advance,Frame.retain,Table.atSign,Bool.false_eq_true,ite_false] using
      markedWord_sound b0 hQ cert rank dis primes oldPos mark outer false _
        (f.read (round32 reference) center prev) read (negative_fallback_sound b0 both hp hn)
  · have candidate := markedWord_sound (center:=center) b0 hQ cert rank dis primes oldPos mark outer true _
      (f.read (round32 reference) center prev) read (cap_fallback_sound carry hp hn)
    simp only [advance,Frame.retain,Table.atSign,ite_true]
    split
    next enabled =>
      rw [Int.cast_min]
      have mono := signed_decreasing (Q:=Q) (n:=n) (A:=A) (d:=d) (base:=base)
        (a:=(anchor center s:ℤ)) (b:=(b:ℝ)) (dis.mono_left subset_union_right)
        oldPos mark (by exact_mod_cast b0) (by exact_mod_cast enabled)
      exact le_min (mono.trans ((past outer.previous).2.2 true kept)) candidate
    next => exact candidate

theorem seed_sound {Q n A reference lower : ℕ} {base : Finset ℕ} {w : ℕ→ℝ}
    (hard : Table) (center : ℤ) (sound : OrdinarySound Q n A reference lower base hard) :
    markedSound (Frame.seed hard center) (kept32 reference) Q n A reference lower center 0 base ∅ w := by
  intro d s cell
  obtain ⟨pos,neg⟩ := sound (by simpa using cell : Cell reference lower base d s)
  refine ⟨by simpa [Frame.seed] using And.intro pos neg,?_,?_⟩
  · simp [Frame.seed,signed_empty]
  · intro u _
    rw [signed_eq_hard,signed_empty]
    cases u
    · simpa only [Frame.seed,Table.atSign,sign,Bool.false_eq_true,ite_false,
        neg_one_mul,one_mul,Int.cast_neg,neg_mul] using (linear_ge (c:=-anchor center s) pos neg)
    · simpa only [Frame.seed,Table.atSign,sign,ite_true,one_mul] using
        (linear_ge (c:=anchor center s) pos neg)

#print axioms read_sound
#print axioms advance_sound
#print axioms seed_sound

end
end OppermannP2.HalfTerminalQuadratic.Rebased
