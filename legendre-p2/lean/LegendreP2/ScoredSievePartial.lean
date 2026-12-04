module

public import LegendreP2.DyadicOuterPacketRange
public import LegendreP2.DyadicModelInduction

@[expose] public section

namespace LegendreP2.ScoredSieve
open Rosser Rosser.Groups DyadicRosserSchedule
noncomputable section

abbrev mass (s : SieveStep) : ℝ := (s.prime:ℝ)⁻¹
def relative (ss : List SieveStep) (b : Bool) (j : ℕ) :=
  error (density mass ss) (read (model ss)) b j

private theorem prob {s : SieveStep} (pr : s.prime.Prime) : 0≤mass s ∧ mass s<1 := by
  have one : (1:ℝ)<s.prime := by exact_mod_cast pr.one_lt
  exact ⟨inv_nonneg.mpr (by positivity), (inv_lt_one₀ (by positivity)).mpr one⟩

private theorem positive {ss : List SieveStep} (pr : ∀s∈ss,s.prime.Prime) : 0<density mass ss := by
  induction ss with
  | nil=>exact zero_lt_one
  | cons s ss ih=>
    exact mul_pos (sub_pos.mpr (prob (pr _ List.mem_cons_self)).2)
      (ih fun t ht=>pr t (List.mem_cons_of_mem _ ht))

/-- Adding one unclipped prime can only increase either normalized error. -/
theorem relative_cons {s : SieveStep} {ss : List SieveStep}
    (pr : ∀t∈s::ss,t.prime.Prime) {b : Bool} {j : ℕ} (uncut : s.clearLower j=false) :
    relative ss b j≤relative (s::ss) b j := by
  have ps:=prob (pr s List.mem_cons_self)
  have pt (t) (ht : t∈ss) := pr t (List.mem_cons_of_mem s ht)
  have v:=positive pt
  have bracket:= (sieve_brackets mass ss (fun t h=>⟨(prob (pt t h)).1,(prob (pt t h)).2.le⟩)).2
  have L (i) : 0≤errLower (model ss) (density mass ss) i :=
    div_nonneg (sub_nonneg.mpr (bracket i).1) v.le
  have U (i) : 0≤errUpper (model ss) (density mass ss) i :=
    div_nonneg (sub_nonneg.mpr (bracket i).2) v.le
  have inc {x y : ℝ} (hx : 0≤x) (hy : 0≤y) : x≤(x+mass s*y)/(1-mass s) := by
    apply (le_div_iff₀ (sub_pos.mpr ps.2)).mpr
    nlinarith only [mul_nonneg hx ps.1,mul_nonneg ps.1 hy]
  obtain ⟨lower,upper⟩:=relative_errors s j (model ss) v.ne' ps.2.ne
  cases b
  · have eq (xs : List SieveStep) : relative xs false j=errLower (model xs) (density mass xs) j := by
      simp [relative,error,dir,Rosser.Groups.read,errLower]
    rw [eq,eq];change _≤errLower (Rosser.insert s (mass s) (model ss)) ((1-mass s)*density mass ss) j
    rw [lower,if_neg (by simp [uncut])]
    exact inc (L j) (U _)
  · have eq (xs : List SieveStep) : relative xs true j=errUpper (model xs) (density mass xs) j := by
      simp [relative,error,dir,Rosser.Groups.read,errUpper]
    rw [eq,eq];change errUpper (model ss) (density mass ss) j≤errUpper (Rosser.insert s (mass s) (model ss)) ((1-mass s)*density mass ss) j
    rw [upper];apply inc (U j)
    split_ifs
    · exact L _
    · exact zero_le_one

/-- The partial final score group at a real prime threshold is bounded by
the full group. The strict prime threshold includes the equality case. -/
theorem relative_below (ss : List SieveStep) (x : ℝ)
    (ordered : (ss.map SieveStep.prime).Pairwise (·>·))
    (pr : ∀s∈ss,s.prime.Prime) (plain : ∀s∈ss,∀j,s.clearLower j=false) (b : Bool) (j : ℕ) :
    relative (ss.filter (fun s=>decide ((s.prime:ℝ)<x))) b j≤relative ss b j := by
  induction ss with
  | nil=>rfl
  | cons s ss ih=>
    obtain ⟨desc,tail⟩:=List.pairwise_cons.mp ordered
    by_cases small : (s.prime:ℝ)<x
    · have all : (s::ss).filter (fun t=>decide ((t.prime:ℝ)<x))=s::ss := by
        apply List.filter_eq_self.mpr
        intro t ht
        apply decide_eq_true
        rcases List.mem_cons.mp ht with rfl|ht
        · exact small
        · exact lt_trans (Nat.cast_lt.mpr (desc t.prime (List.mem_map.mpr ⟨t,ht,rfl⟩))) small
      rw [all]
    · rw [List.filter_cons_of_neg (by simpa using small)]
      exact (ih tail (fun t ht=>pr t (List.mem_cons_of_mem _ ht))
        (fun t ht=>plain t (List.mem_cons_of_mem _ ht))).trans
        (relative_cons pr (plain s List.mem_cons_self j))

abbrev noClip (_ _ : ℕ) := false
def atThreshold (z : ℕ) (x : ℝ) :=
  (schedule noClip z).filter (fun s=>decide ((s.prime:ℝ)<x))

private theorem plain {z : ℕ} {s : SieveStep} (h : s∈schedule noClip z) (j : ℕ) :
    s.clearLower j=false := by
  induction z with
  | zero=>simp [schedule] at h
  | succ z ih=>
    rcases List.mem_append.mp h with top|rest
    · cases ls : primes (z+1) with
      | nil=>simp [ls,maskedSteps] at top
      | cons p ps=>
        simp only [ls,maskedSteps,List.mem_cons,steps,List.mem_map] at top
        obtain eq|⟨q,_,eq⟩:=top
        · subst s;rfl
        · subst s;rfl
    · exact ih rest

/-- Every prime strictly below the requested real cutoff, including a
partially filled top score group, occurs in the ordinary sieve exactly once. -/
theorem threshold_mem {p z : ℕ} {x : ℝ} (cap : x^4≤(2:ℝ)^z) :
    p∈((atThreshold z x).map SieveStep.prime) ↔ p.Prime ∧ (p:ℝ)<x := by
  constructor
  · rintro hp
    obtain ⟨s,m,rfl⟩:=List.mem_map.mp hp
    obtain ⟨h,low⟩:=List.mem_filter.mp m
    exact ⟨pr h,of_decide_eq_true low⟩
  · rintro ⟨prime,small⟩
    have val : (p:ℝ)^4≤(2:ℝ)^z:=(pow_le_pow_left₀ (Nat.cast_nonneg p) small.le 4).trans cap
    have fits : CompletePrimes.score p≤z:=(score_iff prime.pos).mpr (by exact_mod_cast val)
    obtain ⟨s,hs,eq⟩:=List.mem_map.mp (member (cutAt:=noClip) |>.mpr ⟨prime,fits⟩)
    exact List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨hs,decide_eq_true (eq ▸ small)⟩,eq⟩

/-- A single replay over full integer score groups controls both normalized
errors for every real prime cutoff below the enclosing score. -/
theorem partial_of_replay (bt : DusartReduction.ButheTheta2) (theta : DyadicPrimeMass.Theta4)
    {Z L : ℕ} (cap : Z≤8192) (E : ℕ→NatTable)
    (checked : ∀v<Z,∀b j,j<L→errorFloorFor widePacket L (v+1) noClip (E v) b j ≤ E (v+1) b j)
    {v j : ℕ} (vz : v≤Z) (hj : j<L) (b : Bool) (x : ℝ) :
    relative (atThreshold v x) b j≤frac (E v b j) := by
  have phys (v) (hv : v≤Z) := packet_and_skip_to_8192 bt theta (hv.trans cap)
  have full:=model_induction_for widePacket (fun v hv=>(phys v hv).1) (fun v hv=>(phys v hv).2)
    noClip E checked v vz b j hj
  exact (relative_below _ x (decreasing _ v) (fun _ h=>pr h) (fun _ h=>plain h) b j).trans full

end
end LegendreP2.ScoredSieve
