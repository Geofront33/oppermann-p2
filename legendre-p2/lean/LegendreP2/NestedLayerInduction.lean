module

public import LegendreP2.NestedStieltjes
public import LegendreP2.NestedDampingIntegral

@[expose] public section

namespace LegendreP2.NestedBJS
open Real Set MeasureTheory NestedDamping NestedTau NestedFirstFailure
open scoped Classical
noncomputable section

private abbrev E : ℝ := (NestedTau.eps:ℝ)
private abbrev K : ℝ := 1.0001199
private theorem ep : 0<E := by norm_num [E,NestedTau.eps]

/-- Domain of the nth nonnegative component of the linear sieve. -/
def validLayer (k : ℕ) (s : ℝ) := 1≤s ∧ (k%2=0 → 2≤s)

/-- BJS (15)–(18). The envelope C(j) bounds f_{j+1}/(2e²h)
and can be certified independently of the value printed in Table 2. -/
structure ComponentBounds (fn : ℕ→ℝ→ℝ) (C : ℕ→ℝ) : Prop where
  first : ∀ s, 1≤s → fn 1 s=fOne s
  positive : ∀ k s, 1≤k → validLayer k s → 0≤fn k s
  decreases : ∀ k s, 1≤k → validLayer k s → AntitoneOn (fn k) (Ici s)
  integrable : ∀ k s, 1≤k → validLayer k (s-1) → IntegrableOn (fun t=>fn k (t-1)) (Ioi s)
  ordinary : ∀ k s, 1≤k → 2≤s → (k%2=0 → 3≤s) → (∫ t in Ioi s,fn k (t-1))=s*fn (k+1) s
  low : ∀ k s, 1≤k → k%2=0 → 1≤s → s≤3 → (∫ t in Ioi (3:ℝ),fn k (t-1))=s*fn (k+1) s
  bound : ∀ k s, 1≤k → validLayer k s → fn k s≤2*C (k-1)*damping s

/-- All comparisons from (31) that are used in the induction. Indices
of C and T start at zero for the component f₁. -/
structure ErrorRecurrence (C T : ℕ→ℝ) : Prop where
  initial : 3≤T 0
  cp : ∀ j, 0≤C j
  tp : ∀ j, 0<T j
  normal : ∀ j (i : Fin 6), ((j+2)%2=0 ∨ i=5) →
    ((kappa i:ℝ)+(gamma true i+(kappa i:ℝ))*(NestedTau.eps : ℝ))*T j+2*gamma true i*C j+2*C (j+1)≤T (j+1)
  small : ∀ j, (j+2)%2=1 →
    (0.9214+(5+4*(NestedTau.eps : ℝ))*(NestedTau.eps : ℝ))*T j+6*(1+(NestedTau.eps : ℝ))*C j+2*(2+(NestedTau.eps : ℝ))*C (j+1)≤T (j+1)

private theorem damp_pos {s:ℝ} (sp : 0<s) : 0<damping s := by unfold damping; positivity

private theorem damp_anti {a b:ℝ} (ap : 0<a) (le : a≤b) : damping b≤damping a := by
  have h : 3/b ≤ 3/a := div_le_div_of_nonneg_left (by norm_num) ap le
  have exp' : exp (-max 0 (b-2))≤exp (-max 0 (a-2)) :=
    exp_le_exp.mpr (neg_le_neg (max_le_max_left _ (by linarith)))
  exact mul_le_mul (min_le_min_left _ h) exp' (exp_pos _).le (le_min (by norm_num) (by positivity))

private theorem shifted {fn : ℕ→ℝ→ℝ} {C T : ℕ→ℝ} (model : ComponentBounds fn C) (rc : ErrorRecurrence C T)
    {k : ℕ} (hk : 1≤k) {s : ℝ} (valid : validLayer k (s-1)) :
    let U := fun x=>envelope fn T k (x-1)
    AntitoneOn U (Ici s) ∧ (∀ x, s≤x → 0≤U x) ∧ IntegrableOn U (Ioi s) ∧
    (∫ x in Ioi s,U x)=(∫ x in Ioi s,fn k (x-1))+E*T (k-1)*(exp 2*H s) := by
  dsimp only
  have ok {x:ℝ} (h : s≤x) : validLayer k (x-1) := ⟨by linarith [valid.1],fun even=>by linarith [valid.2 even]⟩
  have hpos:=mul_nonneg ep.le (rc.tp (k-1)).le
  have fInt:=model.integrable k s hk valid
  have dInt:=((shifted_integrable s).const_mul (exp 2)).const_mul (E*T (k-1))
  have equal : (fun x=>envelope fn T k (x-1)) =ᵐ[volume.restrict (Ioi s)]
      (fun x=>fn k (x-1)+(E*T (k-1))*(exp 2*h7 (x-1))) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi s))] with x hx
    exact congrArg (fun w=>fn k (x-1)+E*T (k-1)*w) (damping_eq_h7 (ok hx.le).1).symm
  refine ⟨?_,?_,(fInt.add dInt).congr equal.symm,?_⟩
  · intro x hx y hy hxy
    apply add_le_add (model.decreases k (s-1) hk valid (show s-1≤x-1 from sub_le_sub_right hx.out 1) (show s-1≤y-1 from sub_le_sub_right hy.out 1) (sub_le_sub_right hxy 1))
    exact mul_le_mul_of_nonneg_left (damp_anti (by linarith [(ok hx).1]) (by linarith)) hpos
  · intro x hx; exact add_nonneg (model.positive _ _ hk (ok hx))
      (mul_nonneg hpos (damp_pos (by linarith [(ok hx).1])).le)
  · rw [integral_congr_ae equal,integral_add fInt dInt,integral_const_mul,integral_const_mul,←H_eq]

private theorem normal_est {u v d h A X Y G B s I : ℝ} (up : 0≤u) (vp : 0≤v)
    (dp : 0<d) (hp : 0<h) (ap : 0<A) (xp : 0≤X) (bp : 0≤B) (sp : 0<s)
    (hu : u≤2*X*h) (hv : v≤2*Y*d) (shift : h≤G*d) (area : I≤B*s*d) :
    (K-1)*(u+E*A*h)+(K/s)*(s*v+E*A*I) <
      v+E*(((B+(G+B)*E)*A)+2*G*X+2*Y)*d := by
  have e:=ep
  have r : K-1<E := by norm_num [K,E,eps]
  have k : K≤1+E := by norm_num [K,E,eps]
  have h0 : u+E*A*h ≤ 2*X*(G*d)+E*A*(G*d) :=
    add_le_add (hu.trans (mul_le_mul_of_nonneg_left shift (by positivity))) (mul_le_mul_of_nonneg_left shift (by positivity))
  have b0 := (mul_lt_mul_of_pos_right r (show 0<u+E*A*h by positivity)).trans_le (mul_le_mul_of_nonneg_left h0 e.le)
  have b1 := (mul_le_mul_of_nonneg_right r.le vp).trans (mul_le_mul_of_nonneg_left hv e.le)
  have b2 : K/s*(E*A)*I ≤ (1+E)*(E*A)*B*d := calc
    _ ≤ K/s*(E*A)*(B*s*d) := mul_le_mul_of_nonneg_left area (by positivity)
    _ = K*((E*A)*B*d) := by field_simp
    _ ≤ (1+E)*((E*A)*B*d) := mul_le_mul_of_nonneg_right k (by positivity)
    _ = _ := by ring
  calc
    _ = (K-1)*(u+E*A*h)+((K-1)*v + K/s*(E*A)*I)+v := by field_simp; ring
    _ < E*(2*X*(G*d)+E*A*(G*d))+(E*(2*Y*d)+(1+E)*(E*A)*B*d)+v :=
      add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le b0 (add_le_add b1 b2)) le_rfl
    _ = _ := by ring

private theorem small_est {u v d h A X Y s I : ℝ} (up : 0≤u) (vp : 0≤v)
    (dp : 0<d) (hp : 0<h) (ap : 0<A) (xp : 0≤X) (sp : 0<s)
    (hu : u≤2*X*h) (hv : v≤2*Y*d) (shift : h≤s*d) (area : I≤0.9214*s*d) :
    (3*K/s)*(K-1)*(u+E*A*h)+(K^2/s)*(s*v+E*A*I) <
      v+E*((0.9214+(5+4*E)*E)*A+6*(1+E)*X+2*(2+E)*Y)*d := by
  have e:=ep
  have r : 3*K*(K-1)<3*(1+E)*E := by norm_num [K,E,eps]
  have k : K^2≤(1+E)^2 := by norm_num [K,E,eps]
  have k1 : K^2-1≤E*(2+E) := by norm_num [K,E,eps]
  have h0 : u+E*A*h ≤ 2*X*(s*d)+E*A*(s*d) :=
    add_le_add (hu.trans (mul_le_mul_of_nonneg_left shift (by positivity))) (mul_le_mul_of_nonneg_left shift (by positivity))
  have b0 : (3*K/s)*(K-1)*(u+E*A*h) < 3*(1+E)*E*((2*X+E*A)*d) := calc
    _ = (3*K*(K-1)/s)*(u+E*A*h) := by ring
    _ < (3*(1+E)*E/s)*(u+E*A*h) := mul_lt_mul_of_pos_right ((div_lt_div_iff_of_pos_right sp).mpr r) (by positivity)
    _ ≤ (3*(1+E)*E/s)*(2*X*(s*d)+E*A*(s*d)) := mul_le_mul_of_nonneg_left h0 (by positivity)
    _ = _ := by field_simp
  have b1 := (mul_le_mul_of_nonneg_right k1 vp).trans (mul_le_mul_of_nonneg_left hv (show 0≤E*(2+E) by positivity))
  have b2 : K^2/s*(E*A)*I ≤ (1+E)^2*(E*A)*0.9214*d := calc
    _ ≤ K^2/s*(E*A)*(0.9214*s*d) := mul_le_mul_of_nonneg_left area (by positivity)
    _ = K^2*((E*A)*0.9214*d) := by field_simp
    _ ≤ (1+E)^2*((E*A)*0.9214*d) := mul_le_mul_of_nonneg_right k (by positivity)
    _ = _ := by ring
  calc
    _ = (3*K/s)*(K-1)*(u+E*A*h)+((K^2-1)*v+K^2/s*(E*A)*I)+v := by field_simp; ring
    _ < 3*(1+E)*E*((2*X+E*A)*d)+(E*(2+E)*(2*Y*d)+(1+E)^2*(E*A)*0.9214*d)+v :=
      add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le b0 (add_le_add b1 b2)) le_rfl
    _ ≤ _ := by
      apply sub_nonneg.mp
      ring_nf
      positivity

private theorem choose_band {s:ℝ} (s2 : 2≤s) (n : ℕ) (hn : n%2=0 ∨ 3≤s) :
    ∃ i : Fin 6, base i≤s ∧ (n%2=0 ∨ i=5) ∧ h7 (s-1)≤gamma true i*h7 s := by
  by_cases hi : 3≤s
  · exact ⟨5,by norm_num [base]; exact hi,Or.inr rfl,by simpa [gamma] using gamma_above_three hi⟩
  have par := hn.resolve_right hi
  have low (i : Fin 6) (h : i<5) (h0 : base i≤s) (h1 : s≤base i+0.2) :
      ∃ i : Fin 6, base i≤s ∧ (n%2=0 ∨ i=5) ∧ h7 (s-1)≤gamma true i*h7 s := by
    refine ⟨i,h0,Or.inl par,?_⟩
    have hb : base i≤2.8 := by
      unfold base
      have v : (i.val:ℝ)≤4 := by exact_mod_cast (show i.val≤4 by omega)
      linarith
    have g:=gamma_band hb s2 h1
    have eqn : gamma true i=exp (base i+0.2-2) := by
      rw [gamma,if_neg (by omega)]; congr 1; simp [base]; ring
    rwa [eqn]
  by_cases h : s≤2.2
  · exact low 0 (by decide) (by norm_num [base]; exact s2) (by norm_num [base]; linarith)
  by_cases h' : s≤2.4
  · exact low 1 (by decide) (by norm_num [base]; linarith) (by norm_num [base]; linarith)
  by_cases h'' : s≤2.6
  · exact low 2 (by decide) (by norm_num [base]; linarith) (by norm_num [base]; linarith)
  by_cases h''' : s≤2.8
  · exact low 3 (by decide) (by norm_num [base]; linarith) (by norm_num [base]; linarith)
  exact low 4 (by decide) (by norm_num [base]; linarith) (by norm_num [base]; linarith)

private theorem one_step {fn C T} (model : ComponentBounds fn C) (rc : ErrorRecurrence C T)
    (j : ℕ) (prev : OneLayer fn T (j+1)) : OneLayer fn T (j+2) := by
  intro ps z D dom
  dsimp only; intro par
  let s:=Real.log D/Real.log z
  change (j+2)%2=0 → 2≤s at par
  have zz:=dom.z_ge_two; have zd:=dom.z_le_level
  have lz:=Real.log_pos (show 1<z by linarith)
  have s1 : 1≤s := (one_le_div lz).mpr (Real.log_le_log (by linarith) zd)
  have sp:=zero_lt_one.trans_le s1
  have v:=model.positive (j+2) s (by omega) ⟨s1,par⟩
  have vb:=model.bound (j+2) s (by omega) ⟨s1,par⟩
  have den : 0<density t ps := by
    apply List.prod_pos; intro x h; obtain ⟨p,hp,rfl⟩:=List.mem_map.mp h
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (dom.elements p hp).1.one_lt))
  have ej:=ep
  have expand {a b:ℝ} (h : a≤b) : fn (j+2) s+E*a*damping s ≤ fn (j+2) s+E*b*damping s :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h ej.le) (damp_pos sp).le)
  change layer D ps (j+1+1) < density t ps*(fn (j+2) s+E*T (j+1)*damping s)
  by_cases lo : (j+1)%2=0 ∧ s≤3
  · have valid : validLayer (j+1) ((3:ℝ)-1) := ⟨by norm_num,fun _=>by norm_num⟩
    obtain ⟨anti,nn,inte,area⟩:=shifted model rc (by omega : 1≤j+1) valid
    let U := fun x=>envelope fn T (j+1) (x-1)
    have bound:=induction_integral_odd_low dom (by omega : 1≤j+1) lo.1 prev (s:=s) rfl lo.2 U rfl anti nn inte
    rw [area,model.low (j+1) s (by omega) lo.1 s1 lo.2] at bound
    let h:=damping 2
    have p2 : validLayer (j+1) 2 := ⟨by norm_num,fun _=>le_rfl⟩
    have sh := mul_le_mul_of_nonneg_left (gamma_low_boundary s1 lo.2) (exp_pos 2).le
    have shift : damping 2≤s*damping s := by
      rw [←damping_eq_h7 (by norm_num : (1:ℝ)≤2),←damping_eq_h7 s1]
      have q:=mul_le_mul_of_nonneg_right sh sp.le
      field_simp at q
      exact (mul_le_mul_of_nonneg_left q (exp_pos 2).le).trans_eq (by ring)
    have tail : exp 2*H 3≤0.9214*s*damping s := by
      rw [←damping_eq_h7 s1]
      exact (mul_le_mul_of_nonneg_left (lemma10_small s1 lo.2) (exp_pos 2).le).trans_eq (by ring)
    have fit:=small_est (model.positive (j+1) 2 (by omega) p2) v (damp_pos sp) (damp_pos (by norm_num : (0:ℝ)<2)) (rc.tp j)
      (rc.cp j) sp (model.bound (j+1) 2 (by omega) p2) vb shift tail
    have x := fit.trans_le (expand (rc.small j (by omega)))
    apply bound.trans_lt
    exact mul_lt_mul_of_pos_left (by convert x using 1; norm_num [U,envelope]) den
  · have s2 : 2≤s := by
      by_cases odd : (j+1)%2=0
      · have neg := not_and.mp lo odd
        linarith
      · exact par (by omega)
    have hi : (j+1)%2=0 → 3≤s := by intro h; have q := not_and.mp lo h; linarith
    have valid : validLayer (j+1) (s-1) := ⟨by linarith,fun h=>by linarith [hi h]⟩
    obtain ⟨anti,nn,inte,area⟩:=shifted model rc (by omega : 1≤j+1) valid
    let U := fun x=>envelope fn T (j+1) (x-1)
    have bound:=induction_integral dom (by omega : 1≤j+1) prev (s:=s) rfl s2 U rfl anti nn inte
    rw [area,model.ordinary (j+1) s (by omega) s2 hi] at bound
    obtain ⟨i,base_s,usable,ratio⟩:=choose_band s2 (j+2) (by by_cases h : (j+1)%2=0; exact Or.inr (hi h); exact Or.inl (by omega))
    have shift : damping (s-1)≤gamma true i*damping s := by
      rw [←damping_eq_h7 valid.1,←damping_eq_h7 s1]
      exact (mul_le_mul_of_nonneg_left ratio (exp_pos 2).le).trans_eq (by ring)
    have tail : exp 2*H s≤(kappa i:ℝ)*s*damping s := by
      rw [←damping_eq_h7 s1]
      exact (mul_le_mul_of_nonneg_left (lemma10 i base_s) (exp_pos 2).le).trans_eq (by ring)
    have kap : (0:ℝ)≤(kappa i:ℝ) := by exact_mod_cast (by decide +kernel : ∀ i,0≤kappa i) i
    have fit:=normal_est (model.positive (j+1) (s-1) (by omega) valid) v (damp_pos sp) (damp_pos (by linarith [valid.1])) (rc.tp j)
      (rc.cp j) kap sp (model.bound (j+1) (s-1) (by omega) valid) vb shift tail
    apply bound.trans_lt; exact mul_lt_mul_of_pos_left (fit.trans_le (expand (rc.normal j i usable))) den

/-- The full discrete Rosser sieve induction (33), for any supported
continuous component majorants and any error coefficients obeying (31). -/
theorem all_layers {fn C T} (model : ComponentBounds fn C) (rc : ErrorRecurrence C T) (j : ℕ) :
    OneLayer fn T (j+1) := by
  induction j with
  | zero =>
    intro ps z D dom
    dsimp only; intro _
    let s:=Real.log D/Real.log z
    have zz:=dom.z_ge_two; have zd:=dom.z_le_level
    have s1 : 1≤s := (one_le_div (Real.log_pos (by linarith : 1<z))).mpr (Real.log_le_log (by linarith) zd)
    have nonneg : 0≤density t ps := by
      apply List.prod_nonneg; intro x hx; obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hx
      exact (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (dom.elements p hp).1.one_lt))).le
    have h:=bound_first dom
    change layer D ps 1 < density t ps*(fOne s+E*3*damping s) at h
    change layer D ps 1 < density t ps*(fn 1 s+E*T 0*damping s)
    rw [model.first s s1]; apply h.trans_le
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left rc.initial ep.le) (damp_pos (zero_lt_one.trans_le s1)).le)) nonneg
  | succ j ih => exact one_step model rc j ih

/-- Any direct evaluation of the positive step (31) supplies the
coefficient comparisons required by the sieve induction. -/
theorem errorRecurrence_of_step {C T : ℕ→ℝ} (initial : 3≤T 0)
    (cp : ∀ j,0≤C j) (tp : ∀ j,0<T j)
    (next : ∀ j,T (j+1)=step (NestedTau.eps : ℝ) (gamma true) (j+2) (T j) (C j) (C (j+1))) :
    ErrorRecurrence C T := by
  let V (j:ℕ) (i:Fin 6) := ((kappa i:ℝ)+(gamma true i+(kappa i:ℝ))*E)*T j+2*gamma true i*C j+2*C (j+1)
  refine ⟨initial,cp,tp,?_,?_⟩
  · intro j i hi
    rw [next]; unfold step; split_ifs with h
    · change V j i≤maxSix (V j)
      fin_cases i <;> simp [maxSix]
    · have ii:=hi.resolve_left h; subst i; exact le_max_left ..
  · intro j odd
    rw [next]; unfold step; rw [if_neg (by omega)]
    apply (le_max_right ..).trans'
    norm_num [NestedTau.special]

/-- The published recurrence (31), corrected in the five lower bands,
is an instance of the coefficient inequalities used by `all_layers`. -/
theorem table_recurrence : ErrorRecurrence (fun j=>(cp j:ℝ)) (tau (NestedTau.eps : ℝ) (gamma true)) :=
  errorRecurrence_of_step le_rfl cp_pos (tau_positive ep.le true) (fun _=>rfl)

/-- Corrected BJS Proposition 13 for any two convergent coefficient
series, derived from the continuous components and their majorants. -/
theorem raw_of_components {F f fn C T} (models : LayerFunctions F f fn) (components : ComponentBounds fn C)
    (coefficients : ErrorRecurrence C T) {co ce : ℝ}
    (odd : HasSum (fun j=>T (2*j)) co) (even : HasSum (fun j=>T (2*j+1)) ce) : RawBJS F f co ce := by
  apply raw_of_layer_sums models (fun j=>(coefficients.tp j).le) odd even
  exact fun dom j=>all_layers components coefficients j dom

/-- Corrected Proposition 13 for the trace of Table 2. The only inputs
are identities (13)–(17) and the continuous estimate (18), all exposed in
the two structures. -/
theorem raw_of_table_components {F f fn} (models : LayerFunctions F f fn)
    (components : ComponentBounds fn (fun j=>(cp j:ℝ))) : RawBJS F f oddLoss evenLoss := by
  obtain ⟨o,e⟩:=repaired_summable true
  exact raw_of_components models components table_recurrence o.hasSum e.hasSum

end
end LegendreP2.NestedBJS
