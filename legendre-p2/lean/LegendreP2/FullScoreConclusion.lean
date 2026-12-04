module

public import LegendreP2.FullScorePhysical

@[expose] public section

namespace LegendreP2.FullScore
open Rosser Rosser.Groups ScoredSieve ScoredSieve.Design NestedConclusion
open Finset Real
noncomputable section

def volume (n : ℕ) := 2*(n:ℝ)*BlockSieve.V (sieving n)

theorem volume_pos {n : ℕ} (hn : 0<n) : 0<volume n := by
  have vp := BlockSieve.V_pos (B:=sieving n) (fun p hp=>(Nat.mem_primesBelow.mp hp).2)
  unfold volume
  positivity

/-- The signed floor remainders of the base lower sieve and the marked upper
sieves, with the actual Richert charges. -/
def physicalError (n cap : ℕ) := combine n (error n cap)

theorem physical_comparison {n cap : ℕ} (hn : 2≤n) (hl : 0<L n) (fits : (z n)^4≤(2:ℝ)^cap) :
    volume n*Design.main n cap+physicalError n cap≤volume n*actual n:=by
  have prime (p : ℕ) (hp : p∈sieving n) : p.Prime:= (Nat.mem_primesBelow.mp hp).2
  have vp:=BlockSieve.V_pos prime
  have vol := volume_pos (by omega : 0<n)
  have h:=raw_lower hl fits
  have one:=model_and_error n cap 1 false (baseLevel n) (Or.inl rfl)
  have mark (p : ℕ) (hp : p∈marked n):=model_and_error n cap p true (markLevel n p) (Or.inr hp)
  have hy : 1<y n:=one_lt_exp_iff.mpr (mul_pos (by norm_num [NestedModel.v,NestedModel.b]) hl)
  have charge' (p : ℕ) (hp : p∈marked n) : Richert.unitCharge (y n) p/p=Design.charge n p:=by
    have ⟨pr,_,sm⟩:=marked_spec hp
    have pp : 0<(p:ℝ):=by exact_mod_cast pr.pos
    have lo:=(div_le_one (log_pos hy)).mpr (log_le_log pp sm.le)
    rw [Richert.unitCharge,max_eq_right (by linarith)]
    rfl
  have marksum :
      (∑p∈marked n,Richert.unitCharge (y n) p*raw n cap p true (markLevel n p)) =
      2*(n:ℝ)*(∑p∈marked n,Design.charge n p*(model (ordinary n cap)).upper (markLevel n p))+
      ∑p∈marked n,Richert.unitCharge (y n) p*error n cap p true (markLevel n p):=by
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    rw [mark p hp,←charge' p hp]
    simp only [Groups.read,if_true]
    ring
  unfold combine at h
  rw [one,marksum] at h
  change _≤volume n*((∑m∈Richert.rough n (z n),weight n m)/volume n)
  rw [mul_div_cancel₀ _ vol.ne']
  apply le_trans _ h
  unfold physicalError combine volume Design.main
  simp only [Groups.read,Bool.false_eq_true,if_false,Nat.cast_one,div_one]
  rw [mul_assoc (2*(n:ℝ)),mul_div_cancel₀ _ vp.ne']
  ring_nf
  rfl

/-- A normalized main term that pays for the floor error and the square-factor
loss implies the square interval conclusion. -/
theorem inSquare_of_margin {C error : ℝ} (hd : Cutpoints.Dusart56 C) {n cap : ℕ}
    (hn : 2≤n) (hl : 2500≤L n) (fits : (z n)^4≤(2:ℝ)^cap)
    (margin : error + 0.000001 ≤ Design.main n cap)
    (floor : -(error*volume n) ≤ physicalError n cap) : InSquare n := by
  have vol := volume_pos (by omega : 0<n)
  have bounds := physical_comparison hn (by linarith : 0<L n) fits
  apply inSquare_of_actual hd hn hl
  apply le_of_mul_le_mul_left (a:=volume n) _ vol
  linarith only [bounds, floor, mul_le_mul_of_nonneg_left margin vol.le]

theorem inSquare_of_model_and_floor {C : ℝ} (hd : Cutpoints.Dusart56 C) {n cap : ℕ}
    (hn : 2≤n) (hl : 2500≤L n) (fits : (z n)^4≤(2:ℝ)^cap)
    (main : 0.0063≤Design.main n cap) (floor : -(0.0061*volume n)≤physicalError n cap) :
    InSquare n :=
  inSquare_of_margin hd hn hl fits ((by norm_num : (0.0061:ℝ)+0.000001≤0.0063).trans main) floor

end
end LegendreP2.FullScore
