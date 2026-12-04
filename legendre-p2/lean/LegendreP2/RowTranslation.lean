module

public import LegendreP2.RowTrace

@[expose] public section

namespace LegendreP2.FiniteSieve

private theorem coeff_prefix (Q a b : ℕ) (ps : List ℕ) (hab : a≤b) :
    ∀ i≤a, readCoeff (coeffs Q a ps) i = readCoeff (coeffs Q b ps) i := by
  induction ps with
  | nil =>
    intro i hi
    simp [coeffs,readCoeff,show i<a+1 by omega,show i<b+1 by omega]
  | cons p ps ih =>
    intro i hi
    have h₁ : i<a+1 := by omega
    have h₂ : i<b+1 := by omega
    simp only [coeffs,updateCoeff,readCoeff,Array.getElem?_eq_getElem,
      Array.size_ofFn,h₁,h₂,Array.getElem_ofFn,Option.getD_some]
    cases i with
    | zero => exact ih 0 (Nat.zero_le _)
    | succ j =>
      change ((readCoeff _ (j+1)).1 + (readCoeff _ j).1/p,
        (readCoeff _ (j+1)).2 + Elementary.up (readCoeff _ j).2 p) = _
      rw [ih (j+1) hi,ih j (by omega)]
      rfl

private def Shift (top d : ℕ) (t v : Table) : Prop :=
  ∀ s≤top, ∀ u, t.atSign u s = v.atSign u (s+d)

private theorem scan_shift {Q top d : ℕ} (v : ℕ) (ps : List ℕ) {t w : Table} (old : Shift top d t w)
    (u : Bool) (s : ℕ) (hs : s≤top) (j : ℕ) (hj : j≤(top-s)/v) :
    scan Q (fromPrimes Q top v ps) t u s j =
    scan Q (fromPrimes Q (top+d) v ps) w u (s+d) j := by
  induction j with
  | zero =>
    have hp := old s hs true
    change t.pos s=w.pos (s+d) at hp
    simp only [scan,old s hs u,hp]
  | succ j ih =>
    have h := ih (by omega)
    have hdiv : (top-s)/v ≤ top/v := Nat.div_le_div_right (Nat.sub_le _ _)
    have hl := coeff_prefix Q (top/v) ((top+d)/v) ps (Nat.div_le_div_right (by omega)) (j+1) (hj.trans hdiv)
    have prod := (Nat.mul_le_mul_right v hj).trans (Nat.div_mul_le_self (top-s) v)
    have he : s+(j+1)*v≤top := by omega
    have ho := old _ he (flip u (j+1))
    have comm : s+d+(j+1)*v = s+(j+1)*v+d := by omega
    simp only [scan]
    rw [h]
    simp only [fromPrimes,addterm,comm,ho,hl]

private theorem run_shift (Q top d : ℕ) (x y : ℕ→ℕ) (seeds : ∀s≤top,x s=y (s+d)) (bs : Bins) :
    Shift top d (run Q top x bs) (run Q (top+d) y bs) := by
  induction bs with
  | nil =>
    intro s hs u
    cases u <;> simp [run,seed,Table.atSign,seeds s hs]
  | cons b bs ih =>
    obtain ⟨v,ps⟩ := b
    intro s hs u
    have h₁ : s<top+1 := by omega
    have h₂ : s+d<top+d+1 := by omega
    have hh : top+d-(s+d)=top-s := by omega
    have hb (up : Bool) :
        best Q top (fromPrimes Q top v ps) (run Q top x bs) up s =
        best Q (top+d) (fromPrimes Q (top+d) v ps) (run Q (top+d) y bs) up (s+d) := by
      unfold best
      split_ifs with h₁ h₂ h₂
      · exact ih s hs up
      · exact False.elim (h₂ h₁)
      · exact False.elim (h₁ h₂)
      · rw [hh]
        exact congrArg Prod.snd (scan_shift (Q:=Q) v ps ih up s hs (min ps.length ((top-s)/v)) (min_le_right ..))
    cases u <;> simp [run,step,Table.atSign,h₁,h₂,hb]

/-- For a fixed prime cutoff every earlier row is exactly a suffix of the
last row, including the truncated Bonferroni branches and integer rounding. -/
theorem row_shift (e d : ℕ) (bs : Bins) {s : ℕ} (hs : s≤e+127+512) (u : Bool) :
    (row e bs).atSign u s = (row (e+d) bs).atSign u (s+d) := by
  unfold row
  rw [show e+d+127+512 = e+127+512+d by omega]
  apply run_shift _ _ _ _ _ _ _ s hs u
  intro s _
  congr 1
  push_cast
  omega

def shiftTable (d : ℕ) (t : Table) : Table :=
  ⟨fun s => t.pos (s+d),fun s => t.neg (s+d)⟩

/-- The unbounded function equality also handles the default reads beyond
a table and the untruncated seed when the prime partition is empty. -/
theorem row_eq_shift (e d : ℕ) (bs : Bins) :
    row e bs = shiftTable d (row (e+d) bs) := by
  have h (s : ℕ) (u : Bool) :
      (row e bs).atSign u s = (row (e+d) bs).atSign u (s+d) := by
    by_cases h : s≤e+127+512
    · exact row_shift e d bs h u
    cases bs with
    | nil =>
      have eqn : (s:ℤ)-(e+127:ℕ)=((s+d:ℕ):ℤ)-(e+d+127:ℕ) := by push_cast; omega
      push_cast at eqn
      cases u <;> simp [row,run,seed,Table.atSign,eqn]
    | cons c cs =>
      have ha : ¬s<e+127+512+1 := by omega
      have hb : ¬s+d<e+d+127+512+1 := by omega
      cases u <;> simp [row,run,step,Table.atSign,ha,hb]
  cases ht : row e bs with
  | mk pos neg =>
    cases hw : row (e+d) bs with
    | mk pos' neg' =>
      simp only [ht,hw] at h
      exact congrArg₂ Table.mk (funext fun s => h s true) (funext fun s => h s false)

namespace Packed

/-- One packed final table serves all the rows of a common-cutoff group. -/
theorem agree_earlier {e d : ℕ} {bs : Bins} {a : Pair}
    (known : Agree (e+d+127+512) (row (e+d) bs) a) :
    Agree (e+127+512) (row e bs) (a.map (·/radix^d)) := by
  intro s hs
  have h := known (s+d) (by omega)
  have hp := row_shift e d bs hs true
  have hn := row_shift e d bs hs false
  simp only [Table.atSign,if_true,Bool.false_eq_true,if_false] at hp hn
  rw [hp,hn,h]
  simp [Pair.atCell,Pair.map,Pair.signed,digit,Nat.div_div_eq_div_mul,←pow_add,Nat.add_comm]

end Packed
end LegendreP2.FiniteSieve
