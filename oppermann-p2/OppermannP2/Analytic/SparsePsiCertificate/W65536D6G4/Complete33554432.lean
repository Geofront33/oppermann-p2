import OppermannP2.Analytic.SparsePsiCertificate.W65536D6G4.Stage0113

namespace OppermannP2.ButheTransfer

/-- Direct finite ψ estimate from the sparse-block checked prefix. -/
theorem psiBand_sparse_33554432 : PsiBand 33554432 0.81 := by
  intro x hx hi
  exact sparsePsi0113_3_valid.2 x hx (hi.trans_lt (by norm_num [sparsePsi0113_3]))

#print axioms psiBand_sparse_33554432

end OppermannP2.ButheTransfer
