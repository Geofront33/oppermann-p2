import OppermannP2.Analytic.SchoenfeldGreavesMixedLast
import OppermannP2.Analytic.SchoenfeldGreavesMixedRows
import OppermannP2.Analytic.SchoenfeldGreavesNoPsi
import OppermannP2.Analytic.ReciprocalCertificate.T131072G4.Tail12Stage0095

namespace OppermannP2.HalfGreaves.MixedFamily

open ButheTransfer.ReciprocalBins (reciprocal0095_11 reciprocal0095_11_valid)
open ExplicitChebyshevButhe (logDen)
open SchoenfeldUpstream (MixedReciprocalError mixed_last_error_of_carry)

set_option Elab.async false

theorem last_mixed_block : MixedReciprocalError 3200 3264 :=
  mixed_last_error_of_carry (base:=3268999) (budget:=2048000000) (ledger:=reciprocal0095_11)
    (rangeWord:=2048000000) (by decide) (by decide) (by decide +kernel) reciprocal0095_11_valid
    (by decide +kernel) (by norm_num [show logDen = 40960000000000 by decide])

theorem rows_38_to_51_of_prefix (prefixError : MarkPrefixBound) {n : ℕ}
    (score : InFiniteScore 11776 13056 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^12544
  · exact Family128.holds_of_last_block prefixError last_mixed_block ⟨score.1,earlier⟩
  · exact Family64.holds_of_prefix prefixError ⟨(lt_of_not_ge earlier).le,score.2⟩

theorem rows_38_to_51 {n : ℕ} (score : InFiniteScore 11776 13056 n) : HoldsAt n :=
  rows_38_to_51_of_prefix SchoenfeldUpstream.greaves_mark_prefix_error_without_finite_psi score

#print axioms last_mixed_block
#print axioms rows_38_to_51

end OppermannP2.HalfGreaves.MixedFamily
