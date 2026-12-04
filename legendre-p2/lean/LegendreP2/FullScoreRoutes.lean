module

public import LegendreP2.FullScoreSupport
public import LegendreP2.NestedRoute

@[expose] public section

namespace LegendreP2.FullScore
open Rosser Rosser.Groups ScoredSieve ScoredSieve.Design NestedConclusion Real Finset
noncomputable section

theorem no_clear {z : ℕ} {s : SieveStep} (h : s∈DyadicRosserSchedule.schedule noClip z) (j : ℕ) :
    s.clearLower j=false := by
  open DyadicRosserSchedule in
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

theorem actual_monomials (n cap : ℕ) (b : Bool) (j : ℕ) (xs : List ℕ) :
    xs∈monomials (ordinary n cap) b j ↔
      xs.Sublist ((ordinary n cap).map SieveStep.prime) ∧ rank CompletePrimes.score b xs≤j:=by
  apply monomials_exact
  · intro s hs
    exact (DyadicRosserSchedule.label (List.mem_filter.mp hs).1).2.1.symm
  · intro s hs j
    exact no_clear (List.mem_filter.mp hs).1 j

/-- Each term belongs to the real Rosser support at its exact (possibly
nonintegral) level, and determines a unique double-ended factorization. -/
theorem scored_geometry {n cap j p : ℕ} {b : Bool} {xs : List ℕ} {D : ℝ}
    (hn : 2≤n) (level : NestedGeometry.Level ((n^2+2*n:ℕ):ℝ) p D b)
    (room : exp (delta*j)≤D) (term : xs∈monomials (ordinary n cap) b j) :
    let X:ℝ:=(n^2+2*n:ℕ)
    ∃ w : NestedGeometry.Pieces xs,
      NestedGeometry.Route (X^(NestedGeometry.alpha/3)) w ∧
      ∀k : Cell, row k≤w.row→col k≤(p:ℝ)*w.mid.prod →
        Footprint X {k} :=by
  let X:ℝ:=(n^2+2*n:ℕ)
  have hx : 1<X:=by dsimp [X];exact_mod_cast (show 1<n^2+2*n by nlinarith)
  have ⟨sub,h⟩:=(actual_monomials n cap b j xs).mp term
  have full : (ordinary n cap).Sublist (DyadicRosserSchedule.schedule noClip cap):=List.filter_sublist
  have dec :=(DyadicRosserSchedule.decreasing noClip cap).sublist (sub.trans (full.map SieveStep.prime))
  have props (q : ℕ) (hq : q∈xs) : q.Prime ∧ (q:ℝ)≤X^NestedGeometry.u := by
    obtain ⟨s,hs,rfl⟩:=List.mem_map.mp (sub.subset hq)
    obtain ⟨hf,hz⟩:=List.mem_filter.mp hs
    refine ⟨DyadicRosserSchedule.pr hf,(of_decide_eq_true hz).le.trans_eq ?_⟩
    rw [rpow_def_of_pos (zero_lt_one.trans hx),z]
    congr 1
    unfold L X NestedModel.u NestedGeometry.u
    push_cast;ring
  have realSupport:=rank_real (P:=1) (by decide) (by simpa only [Nat.cast_one,one_mul] using room)
    (fun q hq=>(props q hq).1) h
  obtain ⟨w,route,bounds⟩:=NestedGeometry.paper_geometry hx level realSupport dec
    (fun q hq=>(props q hq).1.one_lt.le) (fun q hq=>(props q hq).2)
  refine ⟨w,route,?_⟩
  intro k hr hc
  let M:=2^k.1
  let N:=2^k.2
  have mr : (M:ℝ)=row k:=by simp [M,row]
  have nc : (N:ℝ)=col k:=by simp [N,col]
  have mr' : M≤w.row:=by exact_mod_cast (mr ▸ hr : (M:ℝ)≤w.row)
  have nc' : N≤p*w.mid.prod:=by exact_mod_cast (nc ▸ hc : (N:ℝ)≤p*w.mid.prod)
  obtain ⟨a,rc,ra,ca,cc⟩:=bounds M N mr' nc'
  have prod : (M:ℝ)*N=area k:=by rw [mr,nc,area_eq]
  rw [prod] at a ra ca
  rw [mr] at rc ra
  rw [nc] at cc
  have ci : area k*col k≤(X^NestedGeometry.beta)^2:=by
    apply le_trans _ ca
    apply mul_le_mul_of_nonneg_left _ (by dsimp [area];positivity)
    rw [←nc];exact_mod_cast le_max_right M N
  constructor <;> intro w hw <;> obtain rfl:=mem_singleton.mp hw
  · simpa only [show NestedGeometry.G=11/20 by norm_num [NestedGeometry.G]] using a
  · simpa only [show NestedGeometry.alpha+NestedGeometry.u=2*(11/20-14/29)+31/250 by norm_num [NestedGeometry.alpha,NestedGeometry.G,NestedGeometry.beta,NestedGeometry.u]] using rc
  · convert cc using 2 <;> norm_num [NestedGeometry.vmax]
  · simpa only [show 4*NestedGeometry.alpha/3+NestedGeometry.G=4*(2*(11/20-14/29))/3+11/20 by norm_num [NestedGeometry.alpha,NestedGeometry.G,NestedGeometry.beta]] using ra
  · exact ci

private theorem floor_room {c L : ℝ} (hc : 0≤c*L) :
    exp (delta*⌊c*L/delta⌋₊)≤exp (L*c):=by
  apply exp_le_exp.mpr
  have le:=Nat.floor_le (div_nonneg hc delta_pos.le)
  linarith only [(le_div_iff₀ delta_pos).mp le]

theorem base_room {n : ℕ} (hl : 0<L n) :
    exp (delta*baseLevel n)≤((n^2+2*n:ℕ):ℝ)^NestedGeometry.G :=by
  have xp:=(Real.log_pos_iff (by positivity : 0≤((n^2+2*n:ℕ):ℝ))).mp hl
  rw [rpow_def_of_pos (zero_lt_one.trans xp)]
  have go :=floor_room (c:=(NestedModel.G:ℝ)) (L:=L n) (mul_nonneg (by norm_num [NestedModel.G]) hl.le)
  change exp (delta*baseLevel n)≤exp (L n*NestedGeometry.G)
  simpa only [baseLevel,show NestedGeometry.G=(NestedModel.G:ℝ) by norm_num [NestedGeometry.G,NestedModel.G]] using go

theorem mark_level {n p : ℕ} (hl : 0<L n) (hp : p∈marked n) :
    let X:ℝ:=(n^2+2*n:ℕ)
    let D:=exp (L n*height (time n p))
    NestedGeometry.Level X p D true ∧ exp (delta*markLevel n p)≤D :=by
  obtain ⟨pr,_,_⟩:=marked_spec hp
  have pp : 0<(p:ℝ):=by exact_mod_cast pr.pos
  have xp:=(Real.log_pos_iff (by positivity : 0≤((n^2+2*n:ℕ):ℝ))).mp hl
  have ⟨lo,hi⟩:=marked_time hl hp
  let t:=time n p
  have log_id : L n*t=log p:=by dsimp [t,time];field_simp
  have maxT : t < 125/263 := by simpa [NestedModel.v,NestedModel.b,t] using hi
  have nonneg : 0≤height t:=by
    unfold height;apply le_min <;> norm_num [NestedModel.G,NestedModel.beta] <;> linarith
  constructor
  · apply NestedGeometry.Level.marked t rfl
    · rw [rpow_def_of_pos (zero_lt_one.trans xp)]
      change _=exp (L n*t)
      rw [log_id,exp_log pp]
    · constructor
      · simpa only [t,show NestedGeometry.u=(NestedModel.u:ℝ) by norm_num [NestedGeometry.u,NestedModel.u]] using lo
      · rw [show NestedGeometry.vmax=125/263 by norm_num [NestedGeometry.vmax]];exact maxT.le
    · rw [rpow_def_of_pos (zero_lt_one.trans xp),←exp_log pp,←exp_sub]
      congr 1
      change L n*height t=L n*min NestedGeometry.G (2*NestedGeometry.beta-t)-log p
      rw [←log_id,←mul_sub]
      congr 1
      unfold height
      rw [show (NestedModel.G:ℝ)=NestedGeometry.G by norm_num [NestedModel.G,NestedGeometry.G],
        show (NestedModel.beta:ℝ)=NestedGeometry.beta by norm_num [NestedModel.beta,NestedGeometry.beta]]
      exact (show min (NestedGeometry.G-t) (2*NestedGeometry.beta-2*t)=
          min (NestedGeometry.G-t) ((2*NestedGeometry.beta-t)-t) by congr 1;ring).trans
        (min_sub_sub_right _ _ _)
  · apply floor_room
    exact mul_nonneg nonneg hl.le

end
end LegendreP2.FullScore
