module

public import LegendreP2.CompletePrimeCounts
public meta import LegendreP2.CompletePrimeCounts

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.NestedBucketCounts
open CompletePrimes Finset

def cut (j : ℕ) := min smallLimit (((2^j).sqrt.sqrt)+1)

private theorem cut_bound (j : ℕ) : cut j ≤ smallLimit := min_le_left .. 

private theorem cut_mono : Monotone cut := by
  intro i j h
  exact min_le_min le_rfl (Nat.succ_le_succ (Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt
    (Nat.pow_le_pow_right (by decide : 0 < 2) h))))

private theorem cut_iff {j p : ℕ} (hp : 0 < p) :
    p < cut j ↔ p < smallLimit ∧ score p ≤ j := by
  unfold cut score
  rw [lt_min_iff]
  apply and_congr_right
  intro _
  rw [Nat.lt_succ_iff,Nat.le_sqrt,Nat.le_sqrt,Nat.size_le]
  have eqn : p*p*(p*p) = p^4 := by ring
  have hpow : 0 < p^4 := by positivity
  omega

theorem bucket_interval (j : ℕ) : bucket (j+1) =
    (Ico (cut j) (cut (j+1))).filter (fun p => bits.testBit p) := by
  ext p
  simp only [bucket,mem_filter,primeSet_spec (by decide +kernel : smallLimit ≤ limit),mem_Ico]
  constructor
  · rintro ⟨⟨hs,hp⟩,he⟩
    have h := cut_iff (j:=j) hp.pos
    have h' := cut_iff (j:=j+1) hp.pos
    have hb := (bits_spec (hs.trans_le (by decide +kernel : smallLimit ≤ limit))).mpr hp
    exact ⟨⟨by omega,h'.mpr ⟨hs,he.le⟩⟩,hb⟩
  · rintro ⟨⟨hl,hu⟩,hb⟩
    have hs := hu.trans_le (cut_bound _)
    have hp := (bits_spec (hs.trans_le (by decide +kernel : smallLimit ≤ limit))).mp hb
    have hi := ((cut_iff hp.pos).mp hu).2
    have low := (cut_iff (j:=j) hp.pos).not.mp (Nat.not_lt.mpr hl)
    exact ⟨⟨hs,hp⟩,by omega⟩

def width (j : ℕ) := cut (j+1)-cut j

def word (j : ℕ) := (bits >>> cut j)%2^(width j)

theorem counts (j k : ℕ) (hlen : width j ≤ 8*2^k) :
    (bucket (j+1)).card = countBits k (word j) := by
  rw [bucket_interval,Finset.card_eq_sum_ones,sum_filter,Finset.sum_Ico_eq_sum_range,countBits_spec]
  apply sum_subset_zero_on_sdiff (range_mono hlen)
  · intro q h
    have haway : ¬ q < width j := (mem_sdiff.mp h).2 ∘ mem_range.mpr
    simp [word,haway]
  · intro q h
    have hi : q < width j := mem_range.mp h
    simp only [word,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,hi,decide_true,Bool.true_and]
    rw [Nat.add_comm]
    cases bits.testBit (q+cut j) <;> rfl

/-- Entries are indexed by score minus one, from 1 through 87. -/
def sizes : List ℕ := [
  0,0,0,1,0,0,1,0,0,1,0,1,0,1,
  1,0,2,0,1,2,1,2,2,2,3,3,4,3,
  5,6,5,7,8,10,10,15,14,17,21,23,27,30,
  39,41,51,58,63,83,87,109,126,142,173,192,236,271,
  311,374,425,502,592,688,808,942,1115,1295,1513,1786,2102,2424,
  2873,3350,3933,4646,5431,6380,7477,8764,10328,12066,14218,16714,19557,23097,
  27040,31865,20339]

def correct (j : ℕ) := (bucket (j+1)).card = sizes.getD j 0

theorem from_slice {j k m v : ℕ} (hlen : width j ≤ 8*2^k) (hw : word j=m)
    (hc : countBits k m=v) (hv : v=sizes.getD j 0) : correct j :=
  (counts j k hlen).trans ((congrArg (countBits k) hw).trans (hc.trans hv))

theorem extend {n : ℕ} (h : ∀ i<n, correct i) (hnext : correct n) :
    ∀ i<n+1, correct i := by
  intro i hi
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
  · exact h i hlt
  · exact hnext

theorem empty_range : ∀ i<0, correct i := by omega

open Lean Elab Command Meta in
elab "checkAllSmallBuckets%" : command => liftTermElabM do
  let mut inductionProof := mkConst ``empty_range
  for j in [:87] do
    let m := word j
    let w := width j
    let k := ((w+7)/8).log2+1
    let v := countBits k m
    let hl ← mkDecideProof (←mkAppM ``LE.le #[mkNatLit w,mkNatLit (8*2^k)])
    let chunk := mkAppN (mkConst ``from_slice) #[mkNatLit j,mkNatLit k,mkNatLit m,mkNatLit v,
      hl,←mkEqRefl (mkNatLit m),←mkEqRefl (mkNatLit v),←mkEqRefl (mkNatLit v)]
    let name := Name.str (Name.str ``correct "checked") s!"s{j+1}"
    addDecl (.thmDecl {name,type := mkApp (mkConst ``correct) (mkNatLit j),value := chunk,levelParams := []})
    inductionProof := mkAppN (mkConst ``extend) #[mkNatLit j,inductionProof,mkConst name]
  let type ← inferType inductionProof
  let finalName := Name.str ``correct "all"
  addDecl (.thmDecl {name := finalName,type,value:=inductionProof,levelParams:=[]})

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
checkAllSmallBuckets%

open Lean Elab Term in
elab "allSmallBuckets%" : term => pure (mkConst (Name.str ``correct "all"))

theorem verified (j : ℕ) (hj : j < 87) : (bucket (j+1)).card = sizes.getD j 0 := allSmallBuckets% j hj

end LegendreP2.NestedBucketCounts
