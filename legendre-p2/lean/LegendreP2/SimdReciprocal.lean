module

public import LegendreP2.SimdReadout

@[expose] public section

namespace LegendreP2.FiniteSieve.SimdReciprocal

def mergeHead (b : ReciprocalBin) : List ReciprocalBin → List ReciprocalBin
  | [] => [b]
  | x::xs => if x.score=b.score then ⟨b.score,b.count+x.count,b.mass+x.mass⟩::xs else b::x::xs

def joinBanks (xs ys : List ReciprocalBin) := xs.foldr mergeHead ys

private theorem joinHead (b : ReciprocalBin) (xs ys : List ReciprocalBin) :
    joinBanks (mergeHead b xs) ys = mergeHead b (joinBanks xs ys) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp only [mergeHead]
    split_ifs with he
    · change mergeHead _ (joinBanks xs ys) = mergeHead b (mergeHead x (joinBanks xs ys))
      cases joinBanks xs ys with
      | nil => simp [mergeHead,he]
      | cons y ys =>
        by_cases hy : y.score=x.score
        · simp [mergeHead,hy,he,Nat.add_assoc]
        · simp [mergeHead,hy,he,show y.score≠b.score from fun eq=>hy (eq.trans he.symm)]
    · rfl

private theorem add_eq (k r : ℕ) (xs : List ReciprocalBin) :
    addReciprocal k r xs = mergeHead ⟨k,1,r⟩ xs := by
  cases xs <;> simp [mergeHead,addReciprocal,Nat.add_comm]

def bank (ps : List ℕ) := reciprocalBins (2^70) 0 (scoreList ps)

theorem bank_append (xs ys : List ℕ) : bank (xs++ys) = joinBanks (bank xs) (bank ys) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    by_cases hp : 0<p
    · have eqs (v : List ℕ) : bank (p::v) =
          mergeHead ⟨smallScore p,1,Elementary.up (2^70) p⟩ (bank v) := by
        simp [bank,scoreList,reciprocalBins,hp,add_eq]
      rw [List.cons_append,eqs,eqs,ih,joinHead]
    · have eqs (v : List ℕ) : bank (p::v)=bank v := by simp [bank,scoreList,reciprocalBins,hp]
      rw [List.cons_append,eqs,eqs,ih]

def fromBits (k a m : ℕ) := bank (CompletePrimes.members k a m)

theorem fromBits_join {k a m n lo hi : ℕ} (hm : m≠0) (hN : a+2^k=n)
    (hlo : m%2^(2^k)=lo) (hhi : m >>> (2^k)=hi) {l r v : List ReciprocalBin}
    (hl : fromBits k a lo=l) (hr : fromBits k n hi=r) (hv : joinBanks l r=v) :
    fromBits (k+1) a m=v := by
  unfold fromBits at hl hr ⊢
  simp only [CompletePrimes.members,if_neg hm,hN,hlo,hhi,bank_append,hl,hr,hv]

private theorem score_cut (k p : ℕ) (hp : 0<p) : 128*k≤smallScore p ↔ 2^k≤p := by
  rw [smallScore,Nat.le_log2 (pow_ne_zero _ hp.ne'),Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_iff_left (by decide : 128≠0)

private theorem bank_scores {ps : List ℕ} (k : ℕ) (hs : ∀p∈ps,2^k≤p) :
    ∀ b∈bank ps,128*k≤b.score := by
  induction ps with
  | nil => simp [bank,scoreList,reciprocalBins]
  | cons p ps ih =>
    have hp := hs p (List.mem_cons_self ..)
    have hp0 := (Nat.two_pow_pos k).trans_le hp
    have sc := (score_cut k p hp0).mpr hp
    have is := ih (fun q hq => hs _ (List.mem_cons_of_mem _ hq))
    change ∀ b ∈ (if 0≤p ∧ 0<p then addReciprocal (smallScore p) _ (bank ps) else _), _
    rw [if_pos ⟨Nat.zero_le _,hp0⟩]
    cases eq : bank ps with
    | nil => simpa [addReciprocal] using sc
    | cons a xs =>
      rw [eq] at is
      by_cases e : a.score=smallScore p
      · simp [addReciprocal,e,sc]
        exact fun _ h => is _ (List.mem_cons_of_mem a h)
      · simp [addReciprocal,e,sc]
        exact ⟨is _ (List.mem_cons_self ..),fun _ h => is _ (List.mem_cons_of_mem a h)⟩

private theorem large_bank {ps : List ℕ} (k : ℕ) (hs : ∀p∈ps,2^k≤p) :
    reciprocalBins (2^70) (2^k) (scoreList ps)=bank ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := hs p (List.mem_cons_self ..)
    have hp0 := (Nat.two_pow_pos k).trans_le hp
    change (if 2^k≤p ∧ 0<p then _ else _) = (if 0≤p ∧ 0<p then _ else _)
    rw [if_pos ⟨hp,hp0⟩,if_pos ⟨Nat.zero_le _,hp0⟩]
    exact congrArg (addReciprocal _ _) (ih (fun q hq => hs _ (List.mem_cons_of_mem _ hq)))

private theorem discard {k s r : ℕ} (hs : ¬k≤s) (bs : List ReciprocalBin) :
    (addReciprocal s r bs).filter (fun b => decide (k≤b.score)) =
      bs.filter (fun b => decide (k≤b.score)) := by
  cases bs with
  | nil => simp [addReciprocal,hs]
  | cons b bs =>
    by_cases eq : b.score=s <;> simp [addReciprocal,eq,hs]

theorem at_cutoff (k : ℕ) (ps : List ℕ) (ord : ps.Pairwise (·<·)) :
    reciprocalBins (2^70) (2^k) (scoreList ps) =
      (bank ps).filter (fun b => decide (128*k≤b.score)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨lower,rest⟩ := List.pairwise_cons.mp ord
    by_cases gp : 2^k≤p
    · have all : ∀ q∈p::ps,2^k≤q := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | h
        · exact gp
        · exact gp.trans (lower _ h).le
      rw [large_bank k all,List.filter_eq_self.mpr (fun b h => decide_eq_true (bank_scores k all b h))]
    · by_cases hp : 0<p
      · change (if 2^k≤p ∧ 0<p then _ else _) =
          List.filter _ (if 0≤p ∧ 0<p then addReciprocal (smallScore p) _ (bank ps) else _)
        rw [if_neg (fun h => gp h.1),if_pos ⟨Nat.zero_le _,hp⟩,
          discard (fun h => gp ((score_cut _ _ hp).mp h))]
        exact ih rest
      · simpa [scoreList,reciprocalBins,bank,hp] using ih rest

/-- Count and sum the reciprocals indicated by a bit-mask without constructing
or scoring the individual entries. Each marked integer in this use is positive. -/
def totals : ℕ → ℕ → ℕ → ℕ×ℕ
  | 0,a,m => if m.testBit 0 then (1,Elementary.up (2^70) a) else (0,0)
  | k+1,a,m =>
    if m=0 then (0,0) else
    let l := totals k a (m%2^(2^k))
    let r := totals k (a+2^k) (m >>> (2^k))
    (l.1+r.1,l.2+r.2)

def oneBin (s : ℕ) (v : ℕ×ℕ) : List ReciprocalBin :=
  if v.1=0 then [] else [⟨s,v.1,v.2⟩]

private theorem totals_empty (k a m : ℕ) : (totals k a m).1=0 → (totals k a m).2=0 := by
  induction k generalizing a m with
  | zero => by_cases h : m.testBit 0 <;> simp [totals,h]
  | succ k ih =>
    by_cases h : m=0
    · simp [totals,h]
    · simp only [totals,if_neg h,Nat.add_eq_zero_iff]
      rintro ⟨l,r⟩
      exact ⟨ih _ _ l,ih _ _ r⟩

private theorem join_oneBin (s : ℕ) (x y : ℕ×ℕ)
    (hx : x.1=0 → x.2=0) (hy : y.1=0 → y.2=0) :
    joinBanks (oneBin s x) (oneBin s y) = oneBin s (x.1+y.1,x.2+y.2) := by
  rcases x with ⟨x,x'⟩; rcases y with ⟨y,y'⟩
  by_cases a : x=0 <;> by_cases b : y=0 <;>
    simp_all [oneBin,joinBanks,mergeHead,Nat.add_eq_zero_iff]

private theorem with_constant_score (k a m s : ℕ)
    (all : ∀ p : ℕ, a≤p → p<a+2^k → 0<p ∧ smallScore p=s) :
    fromBits k a m=oneBin s (totals k a m) := by
  induction k generalizing a m with
  | zero =>
    have v := all a le_rfl (by simp)
    by_cases h : m.testBit 0 <;> simp [fromBits,CompletePrimes.members,bank,scoreList,
      reciprocalBins,addReciprocal,h,totals,oneBin,v.1,v.2]
  | succ k ih =>
    by_cases h : m=0
    · simp [fromBits,CompletePrimes.members,h,totals,oneBin,bank,scoreList,reciprocalBins]
    · have left := ih a (m%2^(2^k)) (fun p ha hl => all _ ha (by rw [pow_succ]; omega))
      have right := ih (a+2^k) (m >>> (2^k)) (fun p ha hl => all _ (by omega) (by rw [pow_succ]; omega))
      unfold fromBits at left right ⊢
      simp only [CompletePrimes.members,if_neg h,bank_append,left,right,totals]
      exact join_oneBin s _ _ (totals_empty _ _ _) (totals_empty _ _ _)

theorem uniform_certificate {k a m s : ℕ} {v : ℕ×ℕ} {l : List ReciprocalBin}
    (hp : decide (0<a)=true)
    (lo : decide (2^s≤a^128)=true)
    (hi : decide ((a+2^k-1)^128<2^(s+1))=true)
    (computed : totals k a m=v) (out : oneBin s v=l) : fromBits k a m=l := by
  rw [←out,←computed]
  apply with_constant_score
  intro p ha hlt
  have pos := (of_decide_eq_true hp).trans_le ha
  refine ⟨pos,le_antisymm ?_ ?_⟩
  · apply Nat.lt_succ_iff.mp
    apply (Nat.log2_lt (pow_ne_zero 128 pos.ne')).mpr
    exact (Nat.pow_le_pow_left (by omega : p≤a+2^k-1) 128).trans_lt (of_decide_eq_true hi)
  · exact (Nat.le_log2 (pow_ne_zero _ pos.ne')).mpr ((of_decide_eq_true lo).trans
      (Nat.pow_le_pow_left ha 128))

end LegendreP2.FiniteSieve.SimdReciprocal
