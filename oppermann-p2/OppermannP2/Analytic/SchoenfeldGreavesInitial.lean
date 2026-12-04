import OppermannP2.Analytic.SchoenfeldGreavesPrefix
import OppermannP2.HalfGreavesInitialPrefix

/-! The sixteen exact-group rows need only the first finite ψ remainder. -/

namespace OppermannP2.HalfGreaves

theorem initial_bridge_of_first_psi_remainder
    (rest : TailPrimeInputs.PsiRemainder SparsePsiEarly.bound (5*10^10) 0.81)
    {n : ℕ} (lower : 2^39-1≤n) (upper : n≤2^55-1) : HoldsAt n :=
  initial_bridge_of_prefix (SchoenfeldUpstream.greaves_mark_prefix_error_of_first_psi_remainder rest)
    lower upper

#print axioms initial_bridge_of_first_psi_remainder

end OppermannP2.HalfGreaves
