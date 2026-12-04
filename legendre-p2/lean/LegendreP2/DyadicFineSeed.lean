module

public import LegendreP2.DyadicFineWheel

@[expose] public section

namespace LegendreP2.DyadicBlockMachine.Fine
open Finset BlockSieve
open FiniteSieve.SimdWords (digit)

def sixFee (b : Bool) (x : ℕ) :=
  if b then min (Elementary.up (3*x^2) S) (max (S/2) (3*x-S))
  else min S (Elementary.up (4*x^2) S)

def wheelFee : List ℕ → Bool → ℕ → ℕ
  | [],b,x => sixFee b x
  | p::ps,b,x =>
    let r:=Elementary.up (p*wheelFee ps b x+wheelFee ps (!b) (p*x)) (p-1)
    if b then r else min S r

def fineD (k s : ℕ) := Grid.upper (8*((s:ℤ)-16*(k:ℤ)))
def seedAt (k : ℕ) (b : Bool) (s : ℕ) := wheelFee [11,7,5] b (fineD k s)

theorem fineD_bound {n d s k : ℕ} (hn : 2^k≤n) (hs : d^16≤2^s) : (d:ℝ)/n≤(fineD k s:ℝ)/S := by
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr ((Nat.two_pow_pos _).trans_le hn)
  have ub : (d:ℝ)≤(2:ℝ)^((s:ℝ)/16) := by
    apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (Real.rpow_nonneg (by norm_num) _) (by decide : 16≠0)).mp
    rw [←Real.rpow_mul_natCast (by norm_num),show (s:ℝ)/16*(16:ℕ)=s by push_cast;ring,Real.rpow_natCast]
    exact_mod_cast hs
  have eq : Cutpoints.edge ((8*((s:ℤ)-16*(k:ℤ)):ℤ):ℝ)=(2:ℝ)^((s:ℝ)/16)/(2:ℝ)^k := by
    unfold Cutpoints.edge; rw [←Real.rpow_natCast 2 k,←Real.rpow_sub (by norm_num)];congr 1;push_cast;ring
  have h:=Grid.upper_bound (8*((s:ℤ)-16*(k:ℤ)))
  rw [eq] at h
  refine (div_le_div₀ (by positivity) ub (by positivity) (by exact_mod_cast hn : (2:ℝ)^k≤n)).trans ?_
  apply (le_div_iff₀ (by norm_num [S] : 0<(S:ℝ))).mpr
  simpa only [fineD,S,Grid.Q,mul_comm] using h

def Accurate (n : ℕ) (P : Finset ℕ) (f : Bool→ℕ→ℕ) : Prop :=
  ∀d x : ℕ,0<d → (d:ℝ)/n≤(x:ℝ)/S →
    -((f false x:ℝ)/S)≤T n d P/V P-1 ∧ T n d P/V P-1≤(f true x:ℝ)/S

private theorem weighted_nonneg (n d : ℕ) (P : Finset ℕ) : 0≤T n d P := by
  apply mul_nonneg (by positivity); apply Finset.sum_nonneg;intro m _
  split_ifs
  · exact div_nonneg (le_max_left ..) (Nat.cast_nonneg _)
  · rfl

private theorem accurate_six {n : ℕ} (hn : 0<n) : Accurate n {2,3} sixFee := by
  intro d x hd hx
  let a:ℝ:=(n:ℝ)/d
  let c:ℝ:=((n:ℝ)^2+n)/d
  let m:=Greaves.Wheel.mass 6 Greaves.Wheel.Six.classes a c
  have ap : 0<a := div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hd)
  have si : 0<(S:ℝ) := by norm_num [S]
  have rr := Greaves.Wheel.Six.residual ap.le c
  change -4≤3*m-a^2 ∧ 3*m-a^2≤3 at rr
  obtain ⟨mn,tiny,large⟩ := Greaves.Wheel.Six.translate_bounds ap.le c
  change 0≤m at mn
  have inva : 1/a≤(x:ℝ)/S := by simpa [a,div_eq_mul_inv,mul_comm] using hx
  have sq := pow_le_pow_left₀ (by positivity : 0≤1/a) inva 2
  have vh : V ({2,3}:Finset ℕ)=1/3 := by norm_num [V]
  rw [vh,six_mass hn hd]
  change -((sixFee false x:ℝ)/S)≤m/a^2/(1/3)-1 ∧ m/a^2/(1/3)-1≤(sixFee true x:ℝ)/S
  have base (G k : ℕ) (hG : (G:ℝ)≤k) : (G:ℝ)/a^2≤(Elementary.up (k*x^2) S:ℝ)/S := by
    have up := coeff_up (k*x^2) S (by decide)
    push_cast at up
    apply (le_div_iff₀ si).mpr
    calc
      _ = ((G:ℝ)*(1/a)^2)*S := by ring
      _ ≤ ((k:ℝ)*((x:ℝ)/S)^2)*S := mul_le_mul_of_nonneg_right (mul_le_mul hG sq (sq_nonneg _) (Nat.cast_nonneg _)) si.le
      _ = (k:ℝ)*x^2/S := by field_simp
      _ ≤ _ := up
  have l := base 4 4 le_rfl
  have u := base 3 3 le_rfl
  simp only [sixFee,Bool.false_eq_true,if_false,if_true,Nat.cast_min,←min_div_div_right si.le]
  rw [div_self si.ne']
  constructor
  · have one : -1≤m/a^2/(1/3)-1 := by linarith only [div_nonneg mn (sq_nonneg a)]
    have four : -4/a^2≤m/a^2/(1/3)-1 := by
      field_simp; linarith only [rr.1]
    by_cases e : (1:ℝ)≤(Elementary.up (4*x^2) S:ℝ)/S
    · rw [min_eq_left e];exact one
    · rw [min_eq_right (le_of_not_ge e)]
      exact (neg_le_neg l).trans (by simpa only [Nat.cast_ofNat,neg_div] using four)
  · apply le_min
    · have three : m/a^2/(1/3)-1≤3/a^2 := by field_simp; linarith only [rr.2]
      exact three.trans u
    · rw [Nat.cast_max,←max_div_div_right si.le]
      by_cases small : a≤2
      · refine le_trans ?_ (le_max_right ..)
        have t : m≤a := tiny small
        have y : m/a^2/(1/3)-1≤3/a-1 := by field_simp; nlinarith only [t]
        have z : (3:ℝ)*x-S≤(3*x-S:ℕ) := by
          by_cases h : S≤3*x
          · simp only [Nat.cast_sub h,Nat.cast_mul,Nat.cast_ofNat,le_refl]
          · have e : (3:ℝ)*x≤S := by exact_mod_cast (le_of_not_ge h)
            rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero];linarith
        have w := (div_le_div_of_nonneg_right z si.le)
        rw [sub_div,div_self si.ne'] at w
        exact y.trans ((sub_le_sub_right (by
          simpa only [mul_one_div,←mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left inva (by norm_num : (0:ℝ)≤3)) 1).trans w)
      · refine le_trans ?_ (le_max_left ..)
        have e : 2*m≤a^2 := large (le_of_not_ge small)
        have hh : ((S/2:ℕ):ℝ)/S=1/2 := by norm_num [S]
        rw [hh];field_simp;linarith only [e]

private theorem add_prime {n p : ℕ} {P : Finset ℕ} {f : Bool→ℕ→ℕ}
    (old : Accurate n P f) (pr : ∀r∈P,r.Prime) (hp : p.Prime) (fresh : p∉P) :
    Accurate n (insert p P) (fun b x=>
      let r:=Elementary.up (p*f b x+f (!b) (p*x)) (p-1)
      if b then r else min S r) := by
  intro d x hd hx
  have px : ((d*p:ℕ):ℝ)/n≤((p*x:ℕ):ℝ)/S := by
    push_cast; simpa only [mul_div_assoc',mul_comm (d:ℝ)] using mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) p)
  have a:=old d x hd hx
  have b:=old (d*p) (p*x) (Nat.mul_pos hd hp.pos) px
  let E := fun d=>T n d P/V P-1
  have pp : 1<(p:ℝ) := by exact_mod_cast hp.one_lt
  have vp:=V_pos pr
  have pos : 0<(p:ℝ)-1 := sub_pos.mpr pp
  have si : 0<(S:ℝ) := by norm_num [S]
  have eq : T n d (insert p P)/V (insert p P)-1=((p:ℝ)*E d-E (d*p))/(p-1) := by
    rw [insert_prime n d p hd hp fresh pr,show V (insert p P)=(1-(p:ℝ)⁻¹)*V P from Finset.prod_insert fresh]
    dsimp [E]
    field_simp [vp.ne',show (p:ℝ)≠0 by positivity,ne_of_gt pp,pos.ne'];ring
  have budget (b : Bool) :
      ((p:ℝ)*((f b x:ℝ)/S)+(f (!b) (p*x):ℝ)/S)/(p-1)≤(Elementary.up (p*f b x+f (!b) (p*x)) (p-1):ℝ)/S := by
    have h:=coeff_up (p*f b x+f (!b) (p*x)) (p-1) (by have := hp.two_le;omega)
    rw [Nat.cast_sub hp.pos,Nat.cast_add,Nat.cast_one,Nat.cast_mul] at h
    calc
      _ = (((p:ℝ)*(f b x)+(f (!b) (p*x):ℝ))/(p-1))/S := by ring
      _ ≤ _ := div_le_div_of_nonneg_right h si.le
  have lower : -((Elementary.up (p*f false x+f true (p*x)) (p-1):ℝ)/S)≤T n d (insert p P)/V (insert p P)-1 := by
    have h := budget false
    rw [eq]
    have s : -(((p:ℝ)*((f false x:ℝ)/S)+(f true (p*x):ℝ)/S)/(p-1))≤((p:ℝ)*E d-E (d*p))/(p-1) := by
      rw [←neg_div]
      apply div_le_div_of_nonneg_right _ pos.le
      dsimp [E]
      linarith only [mul_le_mul_of_nonneg_left a.1 (by positivity : 0≤(p:ℝ)),b.2]
    exact (neg_le_neg h).trans s
  have l0 := div_nonneg (weighted_nonneg n d (insert p P)) (V_pos (B:=insert p P) (fun q h=>by
    rcases mem_insert.mp h with rfl|mem;exact hp;exact pr _ mem)).le
  simp only [Bool.false_eq_true,if_false,if_true,Bool.not_false,Bool.not_true,Nat.cast_min,←min_div_div_right si.le,div_self si.ne']
  constructor
  · by_cases e : (1:ℝ)≤(Elementary.up (p*f false x+f true (p*x)) (p-1):ℝ)/S
    · rw [min_eq_left e];linarith only [l0]
    · rw [min_eq_right (le_of_not_ge e)];exact lower
  · rw [eq]
    apply le_trans _ (budget true)
    apply div_le_div_of_nonneg_right _ pos.le
    simp only [Bool.not_true] at *
    dsimp [E]
    linarith only [mul_le_mul_of_nonneg_left a.2 (le_trans (by norm_num) pp.le),b.1]

theorem wheel_accurate {n : ℕ} (hn : 0<n) : Accurate n (prefixPrimes 14) (wheelFee [11,7,5]) := by
  have six:=accurate_six hn
  have five:=add_prime (p:=5) six (by decide +kernel) (by decide) (by decide)
  have seven:=add_prime (p:=7) five (by decide +kernel) (by decide) (by decide)
  have eleven:=add_prime (p:=11) seven (by decide +kernel) (by decide) (by decide)
  rw [first_prefix,show ({2,3,5,7,11}:Finset ℕ)=insert 11 (insert 7 (insert 5 {2,3})) by decide]
  exact eleven

end LegendreP2.DyadicBlockMachine.Fine
