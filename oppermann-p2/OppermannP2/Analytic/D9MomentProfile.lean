import OppermannP2.Analytic.D9MomentWords

/-! One directed decay bank for every support profile and every group of
at most thirteen terminal channels. -/

namespace OppermannP2.D9CoarseProfile

open Finset Real BrunBudget

set_option Elab.async false

private def momentPowers : Array ℕ := #[
  8796093022208, 7396603090613, 6219777023951, 5230188203118, 4398046511104, 3698301545307, 3109888511976, 2615094101559,
  2199023255552, 1849150772654, 1554944255988, 1307547050780, 1099511627776, 924575386327, 777472127994, 653773525390,
  549755813888, 462287693164, 388736063997, 326886762695, 274877906944, 231143846582, 194368031999, 163443381348,
  137438953472, 115571923291, 97184016000, 81721690674, 68719476736, 57785961646, 48592008000, 40860845337,
  34359738368, 28892980823, 24296004000, 20430422669, 17179869184, 14446490412, 12148002000, 10215211335,
  8589934592, 7223245206, 6074001000, 5107605668, 4294967296, 3611622603, 3037000500, 2553802834,
  2147483648, 1805811302, 1518500250, 1276901417, 1073741824, 902905651, 759250125, 638450709,
  536870912, 451452826, 379625063, 319225355, 268435456, 225726413, 189812532, 159612678,
  134217728, 112863207, 94906266, 79806339, 67108864, 56431604, 47453133, 39903170,
  33554432, 28215802, 23726567, 19951585, 16777216, 14107901, 11863284, 9975793,
  8388608, 7053951, 5931642, 4987897, 4194304, 3526976, 2965821, 2493949,
  2097152, 1763488, 1482911, 1246975, 1048576, 881744, 741456, 623488,
  524288]

def momentPowerWord (s k : ℕ) : ℕ := momentPowers[s*k]?.getD 0

private theorem powers_checked :
    (List.range 97).all (fun e => decide (PowerWord (-(e:ℤ)) 4 (momentPowerWord e 1)))=true := by
  decide +kernel

theorem momentPowerWord_sound {s k : ℕ} (slope : s≤8) (distance : k<13) :
    momentDecay ((s:ℝ)/4) k ≤ value (momentPowerWord s k) := by
  have rangeCheck : s*k<97 := (Nat.mul_le_mul slope (show k≤12 by omega)).trans_lt (by decide)
  have ok := of_decide_eq_true (List.all_eq_true.mp powers_checked (s*k) (List.mem_range.mpr rangeCheck))
  apply momentDecay_word_bound (by decide : 0<4)
  simpa only [momentPowerWord,Nat.mul_one] using ok

def profileMomentWord (basis : ℕ → ℕ) (count slope : ℕ) : ℕ :=
  ((List.range count).map fun k => productWord (basis k) (momentPowerWord slope k)).sum

theorem profileMomentWord_sound {count slope : ℕ} (basis : ℕ → ℝ) (words : ℕ → ℕ)
    (width : count≤13) (rate : slope≤8) (cap : ∀ k<count, basis k ≤ value (words k)) :
    componentMoment (range count) basis Nat.cast ((slope:ℝ)/4) ≤
      value (profileMomentWord words count slope) := by
  apply (componentMoment_word_bound (range count) basis Nat.cast _ words (momentPowerWord slope)
    (fun k hk => cap k (mem_range.mp hk))
    (fun k hk => momentPowerWord_sound rate ((mem_range.mp hk).trans_le width))).trans_eq
  congr 1

def sqrtProfileMomentWord (density : ℕ → ℕ) (count slope : ℕ) : ℕ :=
  profileMomentWord (fun k => upperRoot (density k*unit)) count slope

theorem sqrtProfileMomentWord_sound {count slope : ℕ} (density : ℕ → ℕ)
    (width : count≤13) (rate : slope≤8) :
    componentMoment (range count) (sqrt ∘ value ∘ density) Nat.cast ((slope:ℝ)/4) ≤
      value (sqrtProfileMomentWord density count slope) :=
  profileMomentWord_sound _ _ width rate (fun k _ => rootWord_sound (density k))

def threeQuarterDensityWord (density : ℕ) : ℕ :=
  productWord (upperRoot (density*unit)) (upperRoot (upperRoot (density*unit)*unit))

theorem threeQuarterDensityWord_sound {x : ℝ} {word : ℕ} (nonnegative : 0≤x)
    (capped : x ≤ value word) : x^(3/4:ℝ) ≤ value (threeQuarterDensityWord word) := by
  have root : sqrt x ≤ value (upperRoot (word*unit)) :=
    (sqrt_le_sqrt capped).trans (rootWord_sound word)
  have quarter : sqrt (sqrt x) ≤ value (upperRoot (upperRoot (word*unit)*unit)) :=
    (sqrt_le_sqrt root).trans (rootWord_sound _)
  have split_power : x^(3/4:ℝ)=sqrt x*sqrt (sqrt x) := by
    rw [sqrt_eq_rpow,sqrt_eq_rpow,←rpow_mul nonnegative,←rpow_add_of_nonneg nonnegative (by norm_num) (by norm_num)]
    norm_num
  rw [split_power]
  exact (mul_le_mul root quarter (sqrt_nonneg _) (by unfold value; positivity)).trans
    (productWord_sound _ _)

theorem linear_moment_price_bound {D P N U V W root : ℝ}
    {d p n u v w r : ℕ}
    (hd : D ≤ value d) (hp : P ≤ value p) (hn : N ≤ value n)
    (hu : U ≤ value u) (hv : V ≤ value v) (hw : W ≤ value w) (hr : root ≤ value r)
    (un : 0≤U) (vn : 0≤V) (wn : 0≤W) (l : 0≤D*U+P*V+N*W) :
    root*(D*U+P*V+N*W) ≤
      value (productWord r (productWord d u+productWord p v+productWord n w)) := by
  have term {x y : ℝ} {a b : ℕ} (hx : x≤value a) (hy : y≤value b) (yn : 0≤y) :
      x*y ≤ value (productWord a b) :=
    (mul_le_mul hx hy yn (by unfold value; positivity)).trans (productWord_sound _ _)
  have subtotal : D*U+P*V+N*W ≤ value (productWord d u+productWord p v+productWord n w) := by
    have bound := add_le_add (add_le_add (term hd hu un) (term hp hv vn)) (term hn hw wn)
    simpa only [value,Nat.cast_add,add_div] using bound
  exact (mul_le_mul hr subtotal l (by unfold value; positivity)).trans (productWord_sound _ _)

#print axioms momentPowerWord_sound
#print axioms profileMomentWord_sound
#print axioms threeQuarterDensityWord_sound
#print axioms linear_moment_price_bound

end OppermannP2.D9CoarseProfile
