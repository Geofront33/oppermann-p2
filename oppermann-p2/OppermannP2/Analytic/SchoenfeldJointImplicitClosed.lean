import OppermannP2.Analytic.SchoenfeldJointImplicitVerified
import OppermannP2.Analytic.ReciprocalVerifiedCore
import OppermannP2.HalfJointImplicitBandThrough26260
import OppermannP2.HalfJointImplicitBandThrough26308
import OppermannP2.HalfJointImplicitBandThrough26416

/-! Discharge the compact reciprocal input with the checked carry to `2^28`. -/

namespace OppermannP2.HalfJoint.ImplicitJoint

/-- The joint sieve supplies a distinct-prime P2 witness in both halves on this band. -/
theorem implicit_22636_through_26108 {n : ℕ} (score : InFiniteScore 22636 26108 n) : HoldsAt n :=
  implicit_22636_through_26108_of_compact verified_compact_reciprocal_splices.2.2.1
    verified_compact_reciprocal_splices.2.2.2 score

set_option exponentiation.threshold 32000
set_option maxRecDepth 16000

theorem implicit_22636_through_26260 {n : ℕ} (score : InFiniteScore 22636 26260 n) : HoldsAt n := by
  have mass : ImplicitGroups.MassEdgeBound := verified_joint_mass_edge
  have prefixError : HalfGreaves.MarkPrefixBound :=
    SchoenfeldUpstream.greaves_mark_prefix_error_without_finite_psi
  by_cases before26108 : (n+1)^128 ≤ 2^26108
  · exact implicit_22636_through_26108 ⟨score.1,before26108⟩
  by_cases before26140 : (n+1)^128 ≤ 2^26140
  · exact implicit_band_26108_26140_of_mass mass prefixError ⟨(lt_of_not_ge before26108).le,before26140⟩
  by_cases before26172 : (n+1)^128 ≤ 2^26172
  · exact implicit_band_26140_26172_of_mass mass prefixError ⟨(lt_of_not_ge before26140).le,before26172⟩
  by_cases before26204 : (n+1)^128 ≤ 2^26204
  · exact implicit_band_26172_26204_of_mass mass prefixError ⟨(lt_of_not_ge before26172).le,before26204⟩
  by_cases before26236 : (n+1)^128 ≤ 2^26236
  · exact implicit_band_26204_26236_of_mass mass prefixError ⟨(lt_of_not_ge before26204).le,before26236⟩
  exact implicit_band_26236_26260_of_mass mass prefixError ⟨(lt_of_not_ge before26236).le,score.2⟩

theorem implicit_22636_through_26308 {n : ℕ} (score : InFiniteScore 22636 26308 n) : HoldsAt n := by
  have mass : ImplicitGroups.MassEdgeBound := verified_joint_mass_edge
  have prefixError : HalfGreaves.MarkPrefixBound :=
    SchoenfeldUpstream.greaves_mark_prefix_error_without_finite_psi
  by_cases before26260 : (n+1)^128 ≤ 2^26260
  · exact implicit_22636_through_26260 ⟨score.1,before26260⟩
  by_cases before26276 : (n+1)^128 ≤ 2^26276
  · exact implicit_band_26260_26276_of_mass mass prefixError ⟨(lt_of_not_ge before26260).le,before26276⟩
  by_cases before26292 : (n+1)^128 ≤ 2^26292
  · exact implicit_band_26276_26292_of_mass mass prefixError ⟨(lt_of_not_ge before26276).le,before26292⟩
  exact implicit_band_26292_26308_of_mass mass prefixError ⟨(lt_of_not_ge before26292).le,score.2⟩

theorem implicit_22636_through_26416 {n : ℕ} (score : InFiniteScore 22636 26416 n) : HoldsAt n := by
  have mass : ImplicitGroups.MassEdgeBound := verified_joint_mass_edge
  have prefixError : HalfGreaves.MarkPrefixBound :=
    SchoenfeldUpstream.greaves_mark_prefix_error_without_finite_psi
  by_cases before26308 : (n+1)^128 ≤ 2^26308
  · exact implicit_22636_through_26308 ⟨score.1,before26308⟩
  by_cases before26324 : (n+1)^128 ≤ 2^26324
  · exact implicit_band_26308_26324_of_mass mass prefixError ⟨(lt_of_not_ge before26308).le,before26324⟩
  by_cases before26340 : (n+1)^128 ≤ 2^26340
  · exact implicit_band_26324_26340_of_mass mass prefixError ⟨(lt_of_not_ge before26324).le,before26340⟩
  by_cases before26356 : (n+1)^128 ≤ 2^26356
  · exact implicit_band_26340_26356_of_mass mass prefixError ⟨(lt_of_not_ge before26340).le,before26356⟩
  by_cases before26372 : (n+1)^128 ≤ 2^26372
  · exact implicit_band_26356_26372_of_mass mass prefixError ⟨(lt_of_not_ge before26356).le,before26372⟩
  by_cases before26388 : (n+1)^128 ≤ 2^26388
  · exact implicit_band_26372_26388_of_mass mass prefixError ⟨(lt_of_not_ge before26372).le,before26388⟩
  by_cases before26404 : (n+1)^128 ≤ 2^26404
  · exact implicit_band_26388_26404_of_mass mass prefixError ⟨(lt_of_not_ge before26388).le,before26404⟩
  exact implicit_band_26404_26416_of_mass mass prefixError ⟨(lt_of_not_ge before26404).le,score.2⟩

#print axioms implicit_22636_through_26108
#print axioms implicit_22636_through_26260
#print axioms implicit_22636_through_26308
#print axioms implicit_22636_through_26416

end OppermannP2.HalfJoint.ImplicitJoint
