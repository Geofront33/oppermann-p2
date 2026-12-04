import OppermannP2.HalfGreavesGroups

namespace LegendreP2.Greaves.GroupCertificate

open FiniteSieve (Group)

/-- Restricting the table top only removes coefficient orders that can occur. -/
theorem restrictTop {Q smaller larger : ℕ} {S : Finset ℕ} {g : Group} {α : ℝ}
    (cert : GroupCertificate Q larger S g α) (top_le : smaller ≤ larger) :
    GroupCertificate Q smaller S g α :=
  ⟨cert.score_pos, fun full => cert.full (full.trans top_le), cert.primes, cert.scored,
    fun i order => cert.enclosure i (order.trans top_le)⟩

end LegendreP2.Greaves.GroupCertificate

namespace OppermannP2.HalfGreaves

open LegendreP2.Greaves (GroupCertificate)
open LegendreP2.Greaves.Analytic (group)
open LegendreP2.MarkBuckets (bucket)
open ExplicitPrimeEstimates (ThetaRoot)

/-- Rows may use one master analytic group even when their table tops differ. -/
theorem analytic_certificate_master (root : ThetaRoot) {Q top a b : ℕ} (positive : 0 < Q)
    (top_le : top ≤ 16383) (lo : 2816 ≤ a) (order : a ≤ b) (width : b ≤ a+64) (hi : b ≤ 6656) :
    GroupCertificate Q top (bucket a b) (group Q 16383 a b) 1 :=
  (analytic_certificate root (top:=16383) positive lo order width hi).restrictTop top_le

end OppermannP2.HalfGreaves
