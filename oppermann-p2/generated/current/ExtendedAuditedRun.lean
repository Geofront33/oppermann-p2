import ExtendedPackedRun

/-! Attach checks to the states as they are produced, so a certificate
can verify a batch without evaluating its prefixes a second time. -/

namespace OppermannP2.CoupledLattice.Packed.Extended

abbrev Audit := ℕ → State → Bool

private def accept (audit : Audit) (stage : ℕ) (state : State) : Option State :=
  if audit stage state then some state else none

private theorem accept_eq {audit : Audit} {stage : ℕ} {state result : State}
    (accepted : accept audit stage state=some result) :
    state=result ∧ audit stage state=true := by
  unfold accept at accepted
  split at accepted
  · exact ⟨Option.some.inj accepted, by assumption⟩
  · contradiction

def auditedRun (audit : Audit) (reference last trim start : ℕ) (seed : State) : ℕ → Option State
  | 0 => accept audit start seed
  | n+1 => do
    let before ← auditedRun audit reference last trim start seed n
    let after ← advanceState reference last trim (start+n) before
    accept audit (start+n+1) after

theorem auditedRun_sound {audit : Audit} {reference last trim start count : ℕ} {seed result : State}
    (checked : auditedRun audit reference last trim start seed count=some result) :
    run reference last trim start seed count=some result ∧
      ∀ j ≤ count, audit (start+j) (atStage reference last trim start seed j)=true := by
  induction count generalizing result with
  | zero =>
    obtain ⟨rfl, accepted⟩ := accept_eq checked
    refine ⟨rfl,?_⟩
    intro j live
    have zero : j=0 := by omega
    simpa only [atStage,zero,run,Nat.add_zero,Option.getD_some] using accepted
  | succ n ih =>
    simp only [auditedRun,bind,Option.bind_eq_some_iff] at checked
    obtain ⟨before, earlier, after, update, endpoint⟩ := checked
    obtain ⟨rfl, accepted⟩ := accept_eq endpoint
    obtain ⟨beforeRun, prior⟩ := ih earlier
    have next : run reference last trim start seed (n+1)=some after := by
      rw [run,beforeRun]
      exact update
    refine ⟨next,?_⟩
    intro j live
    by_cases final : j=n+1
    · subst j
      simpa only [atStage,next,Option.getD_some,Nat.add_assoc] using accepted
    · exact prior j (by omega)

theorem auditedRun_join {audit : Audit} {reference last trim start m n : ℕ} {seed middle result : State}
    (left : auditedRun audit reference last trim start seed m=some middle)
    (right : auditedRun audit reference last trim (start+m) middle n=some result) :
    auditedRun audit reference last trim start seed (m+n)=some result := by
  induction n generalizing result with
  | zero =>
    obtain ⟨rfl, _⟩ := accept_eq right
    simpa only [Nat.add_zero] using left
  | succ n ih =>
    simp only [auditedRun,bind,Option.bind_eq_some_iff] at right
    obtain ⟨before, prior, after, update, endpoint⟩ := right
    rw [Nat.add_succ,auditedRun,ih prior]
    simpa only [bind,Option.bind_some,Nat.add_assoc] using
      (Option.bind_eq_some_iff.mpr ⟨after,update,endpoint⟩ :
        (advanceState reference last trim (start+m+n) before).bind
          (accept audit (start+m+n+1))=some result)

#print axioms auditedRun_sound
#print axioms auditedRun_join

end OppermannP2.CoupledLattice.Packed.Extended
