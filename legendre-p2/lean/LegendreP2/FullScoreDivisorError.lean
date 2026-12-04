module

public import LegendreP2.FullScoreSources
public import LegendreP2.NestedPhysical

@[expose] public section

namespace LegendreP2.FullScore.Masks
open Rosser Rosser.Groups ScoredSieve ScoredSieve.Design NestedConclusion NestedGeometry
open NestedWeights Finset Real
open scoped Classical
noncomputable section

theorem accept_rank (j : ℕ) (b : Bool) (xs : List ℕ) :
    accepted deduct gate j b xs ↔ passes j b xs :=by
  induction xs generalizing j b with
  | nil=>simp [accepted,passes,rank]
  | cons p xs ih=>rw [accepted,ih];exact rank_cons.symm

theorem error_eq_moduli (n cap p : ℕ) (b : Bool) (j : ℕ) :
    FullScore.error n cap p b j=∑d∈moduli (ordinary n cap) b j,
      modulusSign d*Bilinear.remainder (n^2:ℕ) (n^2+2*n:ℕ) (d*p:ℕ):=by
  let ss:=ordinary n cap
  have sub : ss.Sublist (DyadicRosserSchedule.schedule noClip cap):=List.filter_sublist
  have pr s (hs : s∈ss):=DyadicRosserSchedule.pr (sub.subset hs)
  have nd:=(DyadicRosserSchedule.nd noClip cap).sublist (sub.map SieveStep.prime)
  let Q:=(NestedDivisors.terms (FullScore.primes n cap)).filter (fun xs=>passes j b xs)
  have qeq : Q=(monomials ss b j).toFinset:=by
    ext xs
    simp only [Q,mem_filter,NestedDivisors.terms,List.mem_toFinset,List.mem_sublists',
      actual_monomials,FullScore.primes,passes,ss]
  have sign (xs : List ℕ) : (xs.map (fun _=>(-1:ℝ))).prod=(-1:ℝ)^xs.length:=by
    induction xs with
    | nil=>simp
    | cons p ps ih=>simp [ih,pow_succ,mul_comm]
  let r (d:ℕ):=Bilinear.remainder (n^2:ℕ) (n^2+2*n:ℕ) (d*p:ℕ)
  have clean (xs : List ℕ) :
      NestedWeights.coefficient deduct gate (fun _=>1) j b xs*r xs.prod=
        (if passes j b xs then (-1:ℝ)^xs.length*r xs.prod else 0):=by
    simp only [NestedWeights.coefficient,accept_rank,sign]
    split_ifs <;> simp_all
  have qnd : (monomials ss b j).Nodup:=List.Nodup.of_map _ (moduli_nodup pr nd b j)
  rw [sum_moduli ss pr nd b j r]
  change (∑xs∈NestedDivisors.terms (FullScore.primes n cap),NestedWeights.coefficient deduct gate _ j b xs*r xs.prod)=_
  simp_rw [clean]
  rw [←sum_filter,show (NestedDivisors.terms (FullScore.primes n cap)).filter (fun xs=>passes j b xs)=_ from qeq,List.sum_toFinset _ qnd]

def harmonics (n cap : ℕ) (b : Bool) (W : ℕ→ℝ) :=
  ∑i∈sources n cap b,W i.1*modulusSign i.2*Bilinear.remainder (n^2:ℕ) (n^2+2*n:ℕ) (i.2*i.1:ℕ)

theorem harmonics_eq (n cap : ℕ) (b : Bool) (W : ℕ→ℝ) :
    harmonics n cap b W=∑p∈marks n b,W p*FullScore.error n cap p b (if b then markLevel n p else baseLevel n):=by
  unfold harmonics sources
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro p hp
    rw [error_eq_moduli,mul_sum,sum_image]
    · apply sum_congr rfl;intro d hd;dsimp;ring
    · intro d _ e _ eq
      exact congrArg Prod.snd eq
  · intro p hp q hq neq
    apply disjoint_left.mpr
    rintro i hi hj
    obtain ⟨d,hd,eqd⟩:=mem_image.mp hi
    obtain ⟨e,he,eqe⟩:=mem_image.mp hj
    exact neq (congrArg Prod.fst (eqd.trans eqe.symm))

theorem physical_eq (n cap : ℕ) :
    physicalError n cap=(3-(NestedModel.b:ℝ))*harmonics n cap false (fun _=>1)-
      harmonics n cap true (fun p=>Richert.unitCharge (y n) p):=by
  simp [physicalError,FullScore.combine,harmonics_eq,marks]

end
end LegendreP2.FullScore.Masks
