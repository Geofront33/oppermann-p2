import OppermannP2.Analytic.ScoreSieveWordMasksCanonical
import OppermannP2.Analytic.ScoreSieveWordMasksFibers
import OppermannP2.Analytic.ScoreSieveCoprime
import OppermannP2.Analytic.ScoreSieveWordMasksTransport

/-! The canonical bins supply the local eligibility gates on the two
seams. A genuine disjoint factorization always passes these gates. -/

namespace OppermannP2.ScoreSieveWordMasks

open Finset EulerScoreLaw ScoreSieveCoprime
open scoped Classical BigOperators

noncomputable section

def CodeEligible (terminal : ℕ → ℤ) (i : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ 3≤p ∧ (∃ w>0, (terminal p,w) ∈ law p) ∧
    actualKey terminal p=i ∧ SplitKey terminal (charge p,terminal p)

theorem key_pos {terminal : ℕ → ℤ} {p : ℕ} (large : 3≤p)
    (choice : ∃ w>0, (terminal p,w) ∈ law p) : 0<actualKey terminal p := by
  have logPos : 0 < Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast (show 1<p by omega))
  have chargePos : (0:ℝ) < (charge p:ℝ) := (div_pos logPos (by norm_num : 0<delta)).trans_le (log_le_charge p)
  have intPos : 0 < charge p := by exact_mod_cast chargePos
  obtain ⟨w,wp,wm⟩ := choice
  have bound := terminal_support large wm wp
  unfold actualKey
  omega

theorem key_bottom_pos {terminal : ℕ → ℤ} {xs : List ℕ} (nonempty : xs≠[])
    (large : ∀ p ∈ xs, 3≤p) (choice : ∀ p ∈ xs, ∃ w>0, (terminal p,w) ∈ law p) :
    0<bot (actualKey terminal) xs := by
  simpa only [bot,List.getLast?_eq_some_getLast nonempty,Option.elim_some] using
    key_pos (large _ (List.getLast_mem nonempty)) (choice _ (List.getLast_mem nonempty))

theorem charge_le_of_key_le {terminal : ℕ → ℤ} {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pChoice : ∃ w>0, (terminal p,w) ∈ law p) (qChoice : ∃ w>0, (terminal q,w) ∈ law q)
    (order : actualKey terminal p≤actualKey terminal q) : charge p≤charge q := by
  rcases le_or_gt p q with pq | qp
  · exact charge_mono pq
  · have reverse := actual_key_order hq qp qChoice pChoice
    exact (congrArg Prod.fst ((actual_key_eq hp hq pChoice qChoice).mp (order.antisymm reverse))).le

theorem key_ordered_envelope {terminal : ℕ → ℤ} {budget : ℤ} {b : Bool} {xs : List ℕ}
    (ordered : xs.Pairwise fun p q => actualKey terminal q≤actualKey terminal p)
    (prime : ∀ p ∈ xs, p.Prime ∧ 3≤p)
    (choices : ∀ p ∈ xs, ∃ w > 0, (terminal p,w) ∈ law p)
    (first : ∀ p rest, xs=p::rest → b=false → 2*charge p < budget)
    (passes : LegendreP2.NestedWeights.accepted (fun l p => l-charge p)
      (fun l p => terminal p<l) budget b xs) :
    ScoreSieveScoreGeometry.Envelope (ScoreSieveScoreGeometry.scaledIntCharge delta charge)
      (delta*(budget:ℝ)) xs := by
  have bOrder := ordered.imp_of_mem fun hp hq e =>
    charge_le_of_key_le (prime _ hq).1 (prime _ hp).1 (choices _ hq) (choices _ hp) e
  apply ScoreSieveScoreGeometry.envelope_scaledIntCharge (by norm_num)
  apply ScoreSievePhysicalSupport.prefix_budget bOrder (fun _ _ => Int.natCast_nonneg _) _ first passes
  intro p hp
  obtain ⟨w,hpos,hmem⟩ := choices p hp
  exact terminal_support (prime p hp).2 hmem hpos

theorem code_eligible_iff {terminal : ℕ → ℤ} {p : ℕ} (prime : p.Prime) (large : 3≤p)
    (choice : ∃ w>0, (terminal p,w) ∈ law p) :
    CodeEligible terminal (actualKey terminal p) ↔ SplitKey terminal (charge p,terminal p) := by
  constructor
  · rintro ⟨q,hq,_,qChoice,eq,split⟩
    rw [←(actual_key_eq hq prime qChoice choice).mp eq]
    exact split
  · intro split
    exact ⟨p,prime,large,choice,rfl,split⟩

theorem disjoint_axes_shared_eligible {terminal : ℕ → ℤ} {xs ys : List ℕ} {i : ℕ}
    (disjoint : Disjoint xs.toFinset ys.toFinset)
    (prime : ∀ p∈xs++ys, p.Prime ∧ 3≤p)
    (choice : ∀ p∈xs++ys, ∃ w>0, (terminal p,w) ∈ law p)
    (shared : Shared (actualKey terminal) xs ys i) : CodeEligible terminal i := by
  obtain ⟨⟨p,hp,ep⟩,⟨q,hq,eq⟩⟩ := shared
  have pm := List.mem_append_left ys hp
  have qm := List.mem_append_right xs hq
  have same := (actual_key_eq (prime q qm).1 (prime p pm).1 (choice q qm) (choice p pm)).mp (eq.trans ep.symm)
  have split := split_key_of_disjoint_axes disjoint (List.mem_toFinset.mpr hp) (List.mem_toFinset.mpr hq)
    (prime p pm).1 (prime q qm).1 (prime p pm).2 (prime q qm).2 same
  rw [←ep]
  exact (code_eligible_iff (prime p pm).1 (prime p pm).2 (choice p pm)).mpr split

theorem common_keys_of_shared_code {terminal : ℕ → ℤ} {xs ys : List ℕ} {mark : ℕ}
    (prime : ∀ p∈xs++ys, p.Prime ∧ 3≤p)
    (choice : ∀ p∈xs++ys, ∃ w>0, (terminal p,w) ∈ law p)
    (outside : mark=1 ∨ mark.Prime ∧ mark∉xs.toFinset)
    (eligible : ∀ i, Shared (actualKey terminal) xs ys i → CodeEligible terminal i) :
    CommonKeys terminal (∏ p ∈ xs.toFinset, p) (mark*(∏ p ∈ ys.toFinset, p)) := by
  refine common_keys_of_marked_axes (fun p hp => prime p (List.mem_append_left ys (List.mem_toFinset.mp hp)))
    (fun p hp => (prime p (List.mem_append_right xs (List.mem_toFinset.mp hp))).1) outside ?_
  intro p pr pc
  have inRow := List.mem_toFinset.mp pr
  have inCol := List.mem_toFinset.mp pc
  have pm := List.mem_append_left ys inRow
  exact (code_eligible_iff (prime p pm).1 (prime p pm).2 (choice p pm)).mp
    (eligible _ ⟨⟨p,inRow,rfl⟩,⟨p,inCol,rfl⟩⟩)

private theorem classical_sdiff_eq (d r : Finset ℕ) :
    @SDiff.sdiff (Finset ℕ) (@Finset.instSDiff ℕ (Classical.decEq ℕ)) d r = d\r := by
  ext p
  simp only [mem_sdiff]

private theorem mem_sharedBins {d : Finset ℕ} {xs ys : List ℕ} {key : ℕ → ℕ} {i : ℕ}
    (column : d\xs.toFinset=ys.toFinset) :
    i ∈ sharedBins d xs.toFinset key ↔ Shared key xs ys i := by
  rw [sharedBins,classical_sdiff_eq,column]
  simp only [mem_inter,mem_image,List.mem_toFinset,Shared]

private theorem mem_tie_singleton (i a b : ℕ) :
    i ∈ (if a=b then {b} else (∅ : Finset ℕ)) ↔ i=b ∧ i=a := by
  by_cases h : a=b
  · simp [h]
  · simp [h]
    omega

theorem sharedBins_front {d : Finset ℕ} {key : ℕ → ℕ} {s c : List ℕ}
    (column : d\s.toFinset=c.toFinset) (ord : (s++c).Pairwise fun p q => key q≤key p)
    (ns : s≠[]) (nc : c≠[]) :
    sharedBins d s.toFinset key = if top key c=bot key s then {bot key s} else ∅ := by
  ext i
  rw [mem_sharedBins column,shared_front ord ns nc,mem_tie_singleton]

theorem sharedBins_mixed {d : Finset ℕ} {key : ℕ → ℕ} {s c h : List ℕ}
    (column : d\(s++h).toFinset=c.toFinset) (ord : (s++c++h).Pairwise fun p q => key q≤key p)
    (ns : s≠[]) (nc : c≠[]) (nh : h≠[]) :
    sharedBins d (s++h).toFinset key =
      (if top key c=bot key s then {bot key s} else ∅) ∪ (if top key h=bot key c then {top key h} else ∅) := by
  ext i
  have second : (i ∈ if top key h=bot key c then {top key h} else (∅ : Finset ℕ)) ↔
      i=top key h ∧ i=bot key c := by
    by_cases eq : top key h=bot key c
    · simp [eq]
    · simp [eq]
      omega
  rw [mem_sharedBins column,shared_mixed ord ns nc nh,mem_union,mem_tie_singleton,second]

def binFactor (r c : Finset ℕ) (key : ℕ → ℕ) (i : ℕ) : ℝ :=
  (Nat.choose ((bin r key i).card+(bin c key i).card) (bin r key i).card:ℝ)⁻¹

theorem binFactor_eq_beta {key : ℕ → ℕ} {xs ys : List ℕ} {i : ℕ}
    (shared : Shared key xs ys i) : (binFactor xs.toFinset ys.toFinset key i : ℂ) =
      tieWeight ((bin xs.toFinset key i).card-1) ((bin ys.toFinset key i).card-1) := by
  obtain ⟨⟨p,hp,ep⟩,⟨q,hq,eq⟩⟩ := shared
  have nonemptyR : 0 < (bin xs.toFinset key i).card := card_pos.mpr ⟨p,by simp [bin,hp,ep]⟩
  have nonemptyC : 0 < (bin ys.toFinset key i).card := card_pos.mpr ⟨q,by simp [bin,hq,eq]⟩
  have a : (bin xs.toFinset key i).card-1+1=(bin xs.toFinset key i).card := by omega
  have b : (bin ys.toFinset key i).card-1+1=(bin ys.toFinset key i).card := by omega
  simp [binFactor,tieWeight,a,b]

theorem fiberWeight_front {d : Finset ℕ} {key : ℕ → ℕ} {count : ℕ → ℕ} {s c : List ℕ}
    (fiber : s.toFinset ∈ rows d key count) (column : d\s.toFinset=c.toFinset)
    (ord : (s++c).Pairwise fun p q => key q≤key p) (ns : s≠[]) (nc : c≠[]) :
    fiberWeight d key count = if top key c=bot key s then binFactor s.toFinset c.toFinset key (bot key s) else 1 := by
  rw [fiberWeight_shared fiber,sharedBins_front column ord ns nc,classical_sdiff_eq,column]
  by_cases h : top key c=bot key s <;> simp [h,binFactor]

/-- When the two seam keys coincide, they contribute one whole-bin
factor. Distinct tied seam keys contribute the product of two factors. -/
theorem fiberWeight_mixed {d : Finset ℕ} {key : ℕ → ℕ} {count : ℕ → ℕ} {s c h : List ℕ}
    (fiber : (s++h).toFinset ∈ rows d key count) (column : d\(s++h).toFinset=c.toFinset)
    (ord : (s++c++h).Pairwise fun p q => key q≤key p) (ns : s≠[]) (nc : c≠[]) (nh : h≠[]) :
    let w := binFactor (s++h).toFinset c.toFinset key
    fiberWeight d key count =
      if top key c=bot key s then
        if top key h=bot key c ∧ bot key s≠top key h then w (bot key s)*w (top key h)
        else w (bot key s)
      else if top key h=bot key c then w (top key h) else 1 := by
  rw [fiberWeight_shared fiber,sharedBins_mixed column ord ns nc nh,classical_sdiff_eq,column]
  by_cases a : top key c=bot key s <;> by_cases b : top key h=bot key c <;>
    by_cases same : bot key s=top key h <;> simp_all [binFactor,mul_comm]

theorem fiberWeight_row_only {d : Finset ℕ} {key : ℕ → ℕ} {count : ℕ → ℕ}
    (fiber : d ∈ rows d key count) : fiberWeight d key count = 1 := by
  rw [fiberWeight_shared fiber]
  simp [sharedBins,classical_sdiff_eq]

def binRank (key : ℕ → ℕ) (xs : List ℕ) (i : ℕ) : ℕ := (bin xs.toFinset key i).card-1

def guardedTie (terminal : ℕ → ℤ) (r c : List ℕ) (a b : ℕ) : ℂ :=
  bit (CodeEligible terminal a)*tieWeight (binRank (actualKey terminal) r a) (binRank (actualKey terminal) c b)

def guardedJoint (terminal : ℕ → ℤ) (r c : List ℕ) (a a' b b' : ℕ) : ℂ :=
  let key := actualKey terminal
  bit (CodeEligible terminal a)*bit (CodeEligible terminal a')*
    jointTie a a' (binRank key r a) (binRank key r a') (binRank key r a)
      (binRank key c b) (binRank key c b') (binRank key c b)

private theorem guardedTie_eq {terminal : ℕ → ℤ} {r c : List ℕ} {i : ℕ}
    (eligible : CodeEligible terminal i) (shared : Shared (actualKey terminal) r c i) :
    guardedTie terminal r c i i = (binFactor r.toFinset c.toFinset (actualKey terminal) i : ℂ) := by
  rw [binFactor_eq_beta shared]
  simp [guardedTie,bit,eligible,binRank]

private theorem guardedJoint_eq {terminal : ℕ → ℤ} {r c : List ℕ} {a b : ℕ}
    (ha : CodeEligible terminal a) (hb : CodeEligible terminal b)
    (sh₁ : Shared (actualKey terminal) r c a) (sh₂ : Shared (actualKey terminal) r c b) :
    guardedJoint terminal r c a b a b = if a=b then
      (binFactor r.toFinset c.toFinset (actualKey terminal) a : ℂ) else
      (binFactor r.toFinset c.toFinset (actualKey terminal) a : ℂ)*
        (binFactor r.toFinset c.toFinset (actualKey terminal) b : ℂ) := by
  rw [binFactor_eq_beta sh₁,binFactor_eq_beta sh₂]
  simp [guardedJoint,jointTie,bit,ha,hb,binRank]

private theorem ofReal_ite (p : Prop) [Decidable p] (x y : ℝ) :
    ((if p then x else y : ℝ) : ℂ) = if p then (x : ℂ) else (y : ℂ) := by
  split <;> rfl

/-- On a genuine front pair the guarded seam is exactly the fiber weight.
An empty ordinary column uses the strict comparison to the zero sentinel. -/
theorem front_coefficient {d : Finset ℕ} {terminal : ℕ → ℤ} {count : ℕ → ℕ} {s c : List ℕ}
    (fiber : s.toFinset ∈ rows d (actualKey terminal) count) (column : d\s.toFinset=c.toFinset)
    (ord : (s++c).Pairwise fun p q => actualKey terminal q≤actualKey terminal p) (ns : s≠[])
    (bottomPos : 0 < bot (actualKey terminal) s) (disjoint : Disjoint s.toFinset c.toFinset)
    (prime : ∀ p ∈ s++c, p.Prime ∧ 3≤p) (choice : ∀ p ∈ s++c, ∃ w>0, (terminal p,w) ∈ law p) :
    let key := actualKey terminal
    seamWeight (top key c) (bot key s) (guardedTie terminal s c (bot key s) (top key c)) =
      (fiberWeight d key count : ℂ) := by
  obtain ⟨os,oc,_⟩ := List.pairwise_append.mp ord
  have ordered := (front_order ns os oc).mp ord
  dsimp only
  rw [seamWeight_eq,ite_eq_left ordered]
  by_cases empty : c=[]
  · have closed : s.toFinset=d := by
      have sub := mem_powerset.mp (mem_filter.mp fiber).1
      rw [←union_sdiff_of_subset sub,column,empty,List.toFinset_nil,union_empty]
    subst c
    rw [ite_eq_right (show top (actualKey terminal) []≠bot (actualKey terminal) s from bottomPos.ne)]
    rw [closed] at fiber
    rw [fiberWeight_row_only fiber,Complex.ofReal_one]
  · rw [fiberWeight_front fiber column ord ns empty]
    by_cases tied : top (actualKey terminal) c=bot (actualKey terminal) s
    · have shared := (shared_front ord ns empty).mpr ⟨rfl,tied.symm⟩
      have good := disjoint_axes_shared_eligible disjoint prime choice shared
      simpa [tied] using guardedTie_eq good shared
    · simp [tied]

/-- On a genuine mixed pair both guards pass whenever their seam ties,
and a tie shared by both seams contributes just one bin factor. -/
theorem mixed_coefficient {d : Finset ℕ} {terminal : ℕ → ℤ} {count : ℕ → ℕ} {s c h : List ℕ}
    (fiber : (s++h).toFinset ∈ rows d (actualKey terminal) count) (column : d\(s++h).toFinset=c.toFinset)
    (ord : (s++c++h).Pairwise fun p q => actualKey terminal q≤actualKey terminal p)
    (ns : s≠[]) (nc : c≠[]) (nh : h≠[]) (disjoint : Disjoint (s++h).toFinset c.toFinset)
    (prime : ∀ p ∈ (s++h)++c, p.Prime ∧ 3≤p)
    (choice : ∀ p ∈ (s++h)++c, ∃ w>0, (terminal p,w) ∈ law p) :
    let key := actualKey terminal
    twoSeamWeight (top key c) (bot key s) (top key h) (bot key c)
      (guardedTie terminal (s++h) c (bot key s) (top key c))
      (guardedTie terminal (s++h) c (top key h) (bot key c))
      (guardedJoint terminal (s++h) c (bot key s) (top key h) (top key c) (bot key c)) =
      (fiberWeight d key count : ℂ) := by
  dsimp only
  obtain ⟨os,oc,_⟩ := List.pairwise_append.mp (List.pairwise_append.mp ord).1
  have oh := (List.pairwise_append.mp ord).2.1
  have order := (mixed_order ns nc nh os oc oh).mp ord
  rw [twoSeamWeight_eq,ite_eq_left order,fiberWeight_mixed fiber column ord ns nc nh]
  by_cases first : top (actualKey terminal) c=bot (actualKey terminal) s
  · have sh₁ := (shared_mixed ord ns nc nh).mpr (Or.inl ⟨rfl,first.symm⟩)
    have e₁ := disjoint_axes_shared_eligible disjoint prime choice sh₁
    by_cases second : top (actualKey terminal) h=bot (actualKey terminal) c
    · have sh₂ := (shared_mixed ord ns nc nh).mpr (Or.inr ⟨rfl,second⟩)
      have e₂ := disjoint_axes_shared_eligible disjoint prime choice sh₂
      have joint := guardedJoint_eq e₁ e₂ sh₁ sh₂
      by_cases same : bot (actualKey terminal) s=top (actualKey terminal) h <;>
        simpa [first,second,same,ofReal_ite,Complex.ofReal_mul] using joint
    · simpa [first,second] using guardedTie_eq e₁ sh₁
  · by_cases second : top (actualKey terminal) h=bot (actualKey terminal) c
    · have sh₂ := (shared_mixed ord ns nc nh).mpr (Or.inr ⟨rfl,second⟩)
      have e₂ := disjoint_axes_shared_eligible disjoint prime choice sh₂
      simpa [first,second] using guardedTie_eq e₂ sh₂
    · simp [first,second]

#print axioms code_eligible_iff
#print axioms disjoint_axes_shared_eligible
#print axioms common_keys_of_shared_code
#print axioms key_bottom_pos
#print axioms key_ordered_envelope
#print axioms sharedBins_front
#print axioms sharedBins_mixed
#print axioms binFactor_eq_beta
#print axioms fiberWeight_front
#print axioms fiberWeight_mixed
#print axioms fiberWeight_row_only
#print axioms front_coefficient
#print axioms mixed_coefficient

end
end OppermannP2.ScoreSieveWordMasks
