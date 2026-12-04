module

public import LegendreP2.GreavesFullWheelFees
public import LegendreP2.GreavesWheelSeed

@[expose] public section

namespace LegendreP2.Greaves.Wheel.Full
open FiniteSieve FiniteTriangle
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

theorem ceilings {a : ℝ} (ap : 0<a) (c : ℝ) {x : ℕ} (hx : (Grid.Q:ℝ)≤2*a*x) :
    (Grid.Q:ℝ)*mass 2310 classes a c/a^2≤positive x ∧
      -((Grid.Q:ℝ)*mass 2310 classes a c/a^2)≤negative x := by
  by_cases ok : 0 < index x ∧ index x<boundMax
  · rw [positive,negative,if_pos ok,if_pos ok,Int.cast_neg,Int.cast_natCast,Int.cast_natCast]
    obtain ⟨localBound,mono⟩:=table.certifies all_bands
    let y:=(Grid.Q:ℝ)*mass 2310 classes a c/a^2
    have main : ((table.get (index x)).low:ℝ)≤y ∧ y≤((table.get (index x)).high:ℝ) := by
      by_cases w : a<2310
      · let j:=⌊128*a⌋₊
        have xp : x≠0 := by rintro rfl;norm_num [Grid.Q] at hx
        have ij : index x≤j := by
          have d : (index x:ℝ)*x≤64*Grid.Q := by exact_mod_cast Nat.div_mul_le_self (64*Grid.Q) x
          apply Nat.le_floor
          apply (le_of_mul_le_mul_right _ (by exact_mod_cast Nat.pos_of_ne_zero xp : (0:ℝ)<x))
          linarith only [d,mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ)≤64)]
        have jw : j<boundMax := by
          apply (Nat.floor_lt (by linarith : 0≤128*a)).mpr
          norm_num [boundMax];linarith
        have j0 : 0<j := ok.1.trans_le ij
        have ordered:=mono (index x) j ok.1 ij (show j≤295679 by change j<295680 at jw;omega)
        have atj:=localBound j j0 (show j≤295679 by change j<295680 at jw;omega)
        have enc:=scale_cell (by decide : 0<2310) classes classes_range phase_bounds ap.le w c
        have value:=@normalized_cell Grid.Q j (scaledNode lower j) (scaledNode upper (j+1))
          (table.get j).low (table.get j).high a (mass 2310 classes a c) j0 ap
          (Nat.floor_le (by linarith)) (Nat.lt_floor_add_one _).le enc atj.1 atj.2
        have ol : ((table.get (index x)).low:ℝ)≤(table.get j).low := by exact_mod_cast ordered.1
        have oh : ((table.get j).high:ℝ)≤(table.get (index x)).high := by exact_mod_cast ordered.2
        exact ⟨ol.trans value.1,value.2.trans oh⟩
      · have nested:=Band.chain (mono (index x) (boundMax-1) ok.1 (Nat.le_sub_one_of_lt ok.2) le_rfl) includes_far
        have val:=past_period (by linarith : 2310≤a) c
        have ol : ((table.get (index x)).low:ℝ)≤far.low := by exact_mod_cast nested.1
        have oh : (far.high:ℝ)≤(table.get (index x)).high := by exact_mod_cast nested.2
        exact ⟨ol.trans val.1,val.2.trans oh⟩
    exact ⟨main.2,neg_le_neg main.1⟩
  · rw [positive,negative,if_neg ok,if_neg ok]
    exact far_sharp ap c hx

theorem seed_sound {n top : ℕ} (xs : ℕ→ℕ)
    (hx : ∀d s : ℕ,0<d→s≤top→d^128≤2^s→(d:ℝ)/H n≤(xs s:ℝ)/Grid.Q) :
    Sound Grid.Q n top primes (seed xs) := by
  intro d s hd hs sc cop sign
  have divides (p : ℕ) (hp : p∈primes) : p∣2310 := by
    simp only [primes,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> decide
  have prime (p : ℕ) (hp : p∈primes) : p.Prime := by
    simp only [primes,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> decide
  have physical:=actual_mass n hd (W:=2310) (by decide) primes divides prime cop
  have dp : 0<(d:ℝ) := by exact_mod_cast hd
  have qp : 0<(Grid.Q:ℝ) := by exact_mod_cast (by decide : 0<Grid.Q)
  have hp : 0<H n := by unfold H;positivity
  have coord:=(div_le_div_iff₀ hp qp).mp (hx d s hd hs sc)
  have radiusBound : (Grid.Q:ℝ)≤2*(radius n/d)*xs s := by
    rw [show 2*(radius n/d)*xs s=H n*xs s/d by unfold radius;ring,le_div_iff₀ dp]
    linarith only [coord]
  have answer:=ceilings (div_pos (radius_pos n) dp) (center n/d) radiusBound
  rw [physical]
  cases sign with
  | false => simpa only [FiniteSieve.sign,Table.atSign,seed,classes,Bool.false_eq_true,if_false,neg_one_mul,
      neg_mul,mul_neg,mul_one,one_mul,mul_div_assoc] using answer.2
  | true => simpa only [FiniteSieve.sign,Table.atSign,seed,classes,if_true,one_mul,mul_one,mul_div_assoc] using answer.1

theorem row_seed_sound {e n : ℕ} (he : 4096≤e) (lo : 2^e≤(n+1)^128) :
    Sound Grid.Q n (e+127+512) primes (seed (fun s=>Grid.upper ((s:ℤ)-(e+127:ℕ)))) := by
  apply seed_sound
  intro d s _ _ sc
  let h:=e+127
  have hp : 0<Cutpoints.edge h := by unfold Cutpoints.edge;positivity
  have hg:=Grid.upper_bound ((s:ℤ)-h)
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,Cutpoints.edge,sub_div,Real.rpow_sub (by norm_num)] at hg
  apply (div_le_div_of_nonneg_left (Nat.cast_nonneg d) hp (row_height he lo)).trans
  apply (div_le_div_of_nonneg_right ((scored_iff d s).mp sc) hp.le).trans
  apply (le_div_iff₀ (by norm_num [Grid.Q] : 0<(Grid.Q:ℝ))).mpr
  simpa [Cutpoints.edge,mul_comm,h] using hg

end LegendreP2.Greaves.Wheel.Full
