module

public import LegendreP2.FiniteRow

@[expose] public section

namespace LegendreP2.FiniteSieve

/-- The actual score groups for the rows with the smallest sieve limit, 256. -/
def bins256 : Bins :=
  [(1021,[251]), (1013,[241]), (1012,[239]), (1007,[233]), (1004,[229]), (1002,[227]),
   (999,[223]), (989,[211]), (978,[199]), (976,[197]), (972,[193]), (970,[191]),
   (960,[181]), (958,[179]), (952,[173]), (946,[167]), (941,[163]), (934,[157]),
   (927,[151]), (925,[149]), (912,[139]), (909,[137]), (901,[131]), (895,[127]),
   (873,[113]), (867,[109]), (863,[107]), (856,[103]), (853,[101]), (845,[97]),
   (829,[89]), (817,[83]), (807,[79]), (793,[73]), (788,[71]), (777,[67]),
   (760,[61]), (753,[59]), (734,[53]), (711,[47]), (695,[43]), (686,[41]),
   (667,[37]), (635,[31]), (622,[29]), (580,[23]), (544,[19]), (524,[17]),
   (474,[13]), (443,[11]), (360,[7]), (298,[5]), (203,[3]), (128,[2])]

private theorem bins256_nodup : (bins256.flatMap Prod.snd).Nodup := by decide +kernel

private theorem bins256_valid : ∀ c∈bins256,
    0<c.1 ∧ ∀ p∈c.2, p.Prime ∧ p^128 ≤ 2^c.1 := by
  have h : bins256.all (fun c => decide (0<c.1) && c.2.all
    (fun p => decide (p.Prime ∧ p^128 ≤ 2^c.1))) := by decide +kernel
  simpa using h

theorem bins256_complete : contents bins256 = Nat.primesBelow 256 := by decide +kernel

theorem row256_sound {e n : ℕ} (he : 4096≤e) (low : 2^e ≤ (n+1)^128) :
    Sound Grid.Q n (e+127+512) (Nat.primesBelow 256) (row e bins256) :=
  bins256_complete ▸ row_sound e n bins256 he low bins256_nodup bins256_valid

/-- The initial dyadic band's lower-bound numerator before deducting marks
and squares. Here 3*(4096-90)-2*(4096+8)=3810. -/
def firstBase : ℤ := -ceilZ ((row 4096 bins256).neg 0 * 3810) 4006

theorem firstBase_sound {n : ℕ} (low : 2^4096 ≤ (n+1)^128) :
    (firstBase:ℝ) ≤ (Grid.Q:ℝ)*(3810/4006)*mass n 1 (Nat.primesBelow 256) := by
  have h := row256_sound (n:=n) (e:=4096) (by decide) low 1 0 (by decide) (by decide)
    (by decide) (fun _ _ => Nat.coprime_one_left _) false
  simp only [sign,Table.atSign, Bool.false_eq_true,if_false,mul_neg,mul_one,neg_mul] at h
  have c := ceilZ_bound ((row 4096 bins256).neg 0 *3810) (by decide : 0<4006)
  unfold firstBase; push_cast at c ⊢
  linarith only [h,c]

theorem firstSquareCost : squareCost Grid.Q 256 4096 = 103348703249 := by decide +kernel

set_option exponentiation.threshold 4200 in
theorem firstRow_of_check {C : ℝ} (hd : Cutpoints.Dusart56 C)
    (checked : 0 < net 4096 256 bins256) {n : ℕ}
    (lo : 2^4096 ≤ (n+1)^128) (hi : (n+1)^128 ≤ 2^4104) : InSquare n :=
  inSquare_of_net hd bins256 (by decide) (by decide) (by decide) lo hi
    bins256_complete bins256_nodup bins256_valid checked

end LegendreP2.FiniteSieve
