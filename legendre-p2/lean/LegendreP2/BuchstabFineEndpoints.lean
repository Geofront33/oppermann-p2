module

public import LegendreP2.BuchstabDataVerified
public import LegendreP2.BuchstabFineLast
public import LegendreP2.BuchstabFineEdges

@[expose] public section

namespace LegendreP2.BuchstabTwoCut.Fine.Ordinary
open FiniteSieve

def Span (l h : ℕ) : Prop := ∀ {n : ℕ}, 2^l≤(n+1)^128 → (n+1)^128≤2^h → InSquare n

theorem combine {l m h : ℕ} (a : Span l m) (b : Span m h) : Span l h := by
  intro n lo hi
  by_cases mid : (n+1)^128≤2^m
  · exact a lo mid
  · exact b (le_of_not_ge mid) hi

theorem of_check {C : ℝ} (hd : Cutpoints.Dusart56 C) {low e : ℕ}
    (supported : 10968≤low ∧ low≤e ∧ e≤15744 ∧ e≤low+600 ∧ 4∣low)
    (check : Valid low e) : Span low (e+8) := by
  obtain ⟨lo,ord,hi,width,aligned⟩ := supported
  unfold Valid at check
  rw [SimdReadData.flatBins_eq (by decide) (by decide)] at check
  intro n hl hu
  exact inSquare_of_spanNet hd _ lo ord width hl hu
    (fun r hr=>read_sound hd _ Data.accurate lo (by omega) width aligned hl hr) check

theorem inSquare11072 {C : ℝ} (hd : Cutpoints.Dusart56 C) :
    Span 10968 11072 := of_check hd (by decide) first_span

theorem inSquare14472_tail {C : ℝ} (hd : Cutpoints.Dusart56 C) :
    Span 14456 14472 :=
  combine (of_check hd (by decide) last_span) (of_check hd (by decide) extra_span)

end LegendreP2.BuchstabTwoCut.Fine.Ordinary
