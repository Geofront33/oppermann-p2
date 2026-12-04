import OppermannP2.Analytic.AdaptiveD9Band

/-! A D8 support profile depends on the first prime bin and sieve level.
The same checked profile can price several second prime bins. -/

namespace OppermannP2.AdaptiveD9CompactPairBanks

open AdaptivePairRepriced (Choice profile)

def SameProfile (base other : Choice) : Prop :=
  other.p=base.p ∧ other.level=base.level ∧ other.penalty16=base.penalty16 ∧
    other.error=base.error ∧ other.support=base.support

instance (base other : Choice) : Decidable (SameProfile base other) := by
  unfold SameProfile
  letI : Decidable (other.support=base.support) :=
    @Array.instDecidableEq _ (@instDecidableEqProd ℕ ℕ Nat.decEq Nat.decEq) other.support base.support
  infer_instance

theorem ProfileChecked.reuse_profile {bank : Banks} {Z : ℕ} {base other : Choice}
    (checked : ProfileChecked bank Z base) (same : SameProfile base other) (ordered : other.p<other.q) :
    ProfileChecked bank Z other := by
  obtain ⟨p,level,penalty,error,support⟩ := same
  obtain ⟨small,large,_,within,start,stop,step,room,read,density⟩ := checked
  refine ⟨p.symm ▸ small,p.symm ▸ large,ordered,p.symm ▸ within,level.symm ▸ start,
    level.symm ▸ stop,level.symm ▸ step,error.symm ▸ room,?_,?_⟩
  · rw [error,penalty,p,level]
    exact read
  · intro k
    have profile_eq : profile other (k.val+1)=profile base (k.val+1) := by
      unfold profile
      rw [support]
    rw [profile_eq]
    have readout (tag : ℕ) : supportWord bank other k tag=supportWord bank base k tag := by
      unfold supportWord
      split
      · rw [penalty,p,level]
      · rfl
      · rfl
    rw [readout]
    exact density k

#print axioms ProfileChecked.reuse_profile

end OppermannP2.AdaptiveD9CompactPairBanks
