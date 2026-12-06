import SpacedQuoteRowBatch

namespace PromotedCutoff.SpacedQuoteProfile

inductive QuoteSelector where
  | leaf (value : QuoteBank)
  | branch (split : ℕ) (left right : QuoteSelector)

def QuoteSelector.flatten : QuoteSelector → List QuoteBank
  | .leaf value => [value]
  | .branch _ left right => left.flatten ++ right.flatten

def QuoteSelector.Check : QuoteSelector → Prop
  | .leaf _ => True
  | .branch split left right => left.flatten.length = split ∧ left.Check ∧ right.Check

instance (tree : QuoteSelector) : Decidable tree.Check :=
  match tree with
  | .leaf _ => isTrue trivial
  | .branch _ left right =>
    haveI := instDecidableCheck left
    haveI := instDecidableCheck right
    inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def QuoteSelector.lookup (i : ℕ) : QuoteSelector → Option QuoteBank
  | .leaf value => if i = 0 then some value else none
  | .branch split left right => if i < split then left.lookup i else right.lookup (i-split)

theorem QuoteSelector.lookup_eq (tree : QuoteSelector) (checked : tree.Check) (i : ℕ) :
    tree.lookup i = tree.flatten[i]? := by
  induction tree generalizing i with
  | leaf value => cases i <;> rfl
  | branch split left right ihLeft ihRight =>
    obtain ⟨hsize, hl, hr⟩ := checked
    simp only [lookup, flatten, List.getElem?_append, hsize]
    by_cases pos : i < split
    · simpa only [dite_eq_left pos, ite_eq_left pos] using ihLeft hl i
    · simpa only [dite_eq_right pos, ite_eq_right pos] using ihRight hr (i-split)

def QuoteSelector.bank (tree : QuoteSelector) (stage group : ℕ) : List Profile :=
  ((tree.lookup ((stage-1)/8)).getD (fun _ _ => [])) stage group

theorem QuoteSelector.sound {frames} {tree : QuoteSelector} (checked : tree.Check)
    (sound : BankSound 6 (indexedBank tree.flatten.toArray) frames) :
    BankSound 6 tree.bank frames := by
  intro stage group r member
  exact sound (stage:=stage) (group:=group) (by
    simpa only [indexedBank, QuoteSelector.bank, tree.lookup_eq checked, List.getElem?_toArray] using member)

end PromotedCutoff.SpacedQuoteProfile
