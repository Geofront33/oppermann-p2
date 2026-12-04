module

public import LegendreP2.DirectJointStep

@[expose] public section
namespace LegendreP2.Joint.Direct25
open Finset FiniteSieve FiniteTriangle

/-- One cell, minimized over the two elementary estimates and all admissible
truncations. Cells outside the reachable triangular range are never read. -/
def updateAt (Q Y top last : ℕ) (D : ℤ) (g : Group) (base before after : Table)
    (old : Channels) (m s : ℕ) (up : Bool) : ℤ :=
  let init := fallback Y (amount Y D m s) ((g.score:ℤ)+D) base after s up
  let orders := min g.size (min (last-m) ((top-s)/g.score))
  (List.range (orders+1)).foldl (fun bound j =>
    if Admissible Y top last D g m s up j then
      min bound (bonferroni Q Y D g before old m s up j)
    else bound) init

section
variable {Q n top last Y v : ℕ} {D : ℤ} {A P B : Finset ℕ} {g : Group}
    {base before after : Table} {old next : Channels} {w : ℕ→ℝ}

theorem update_sound (cert : Greaves.GroupCertificate Q top B g 1) (hQ : 0<Q)
    (full : g.size*g.score≤top → B.card=g.size) (hY : 0<Y) (hb : 0≤(g.score:ℤ)+D)
    (pr : ∀q∈A∪P,q.Prime) (dis : Disjoint (A∪P) B)
    (hw : ∀q∈P,0≤w q ∧ w q≤((g.score:ℤ)+D:ℤ)) (wb : ∀q∈B,w q=((g.score:ℤ)+D:ℤ))
    (levels : v≤g.score) (bounds : ChannelBounds Q n top last Y D A P w v old)
    (initial : Sound Q n top A base) (prior : Sound Q n top (A∪P) before)
    (newHard : Sound Q n top (A∪(P∪B)) after)
    (check : ∀ m s, s≤top → m≤last → (m+1)*g.score≤s →
      let u := decide (Even m)
      updateAt Q Y top last D g base before after old m s u ≤ next m s u) :
    ChannelBounds Q n top last Y D A (P∪B) w g.score next := by
  intro d s m pd live inside anchor cap cop u par
  have hnew (q : ℕ) (hq : q∈P∪B) : 0≤w q ∧ w q≤((g.score:ℤ)+D:ℤ) := by
    rcases mem_union.mp hq with h|h
    · exact hw q h
    · rw [wb q h]; exact ⟨by exact_mod_cast hb,le_rfl⟩
  let value := signedMass Q n d (weighted A (P∪B) w n (amount Y D m s)) u
  let initialFee := fallback Y (amount Y D m s) ((g.score:ℤ)+D) base after s u
  have one : value ≤ (Y:ℝ)*initialFee :=
    fallback_sound hb hY hnew initial newHard pd live cap cop u
  have step (j : ℕ) (ok : Admissible Y top last D g m s u j) :
      value ≤ (Y:ℝ)*bonferroni Q Y D g before old m s u j :=
    bonferroni_sound cert hQ full hY hb pr dis (fun q hq => (hw q hq).1)
      wb levels bounds prior pd anchor cap cop u j par ok
  let price (b : ℤ) (j : ℕ) := if Admissible Y top last D g m s u j then
    min b (bonferroni Q Y D g before old m s u j) else b
  have all (js : List ℕ) (z : ℤ) (hz : value≤(Y:ℝ)*z) :
      value ≤ (Y:ℝ)*(js.foldl price z) := by
    induction js generalizing z with
    | nil => exact hz
    | cons i rest ih =>
      apply ih
      dsimp only [price]
      split
      next ok =>
        rcases le_total z (bonferroni Q Y D g before old m s u i) with lo|hi
        · simpa [min_eq_left lo] using hz
        · simpa [min_eq_right hi] using step i ok
      next => exact hz
  have bound : value ≤ (Y:ℝ)*updateAt Q Y top last D g base before after old m s u :=
    all (List.range (min g.size (min (last-m) ((top-s)/g.score))+1)) initialFee one
  apply bound.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg Y)
  have h := check m s live inside anchor
  subst u
  exact_mod_cast h

end
end LegendreP2.Joint.Direct25
