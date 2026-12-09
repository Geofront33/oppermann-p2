import OppermannP2.Analytic.D9CoarseRefund835
import OppermannP2.Analytic.D9CoarseScaled836
import OppermannP2.Analytic.D9CoarseScaled843
import OppermannP2.Analytic.D9CoarseScaled851
import OppermannP2.Analytic.D9CoarseScaled861
import OppermannP2.Analytic.D9CoarseScaled871
import OppermannP2.Analytic.D9CoarseScaled882
import OppermannP2.Analytic.D9CoarseScaled892
import OppermannP2.Analytic.D9CoarseScaled926Wide
import OppermannP2.Analytic.D9CoarseScaled941Wide
import OppermannP2.Analytic.D9CoarseScaled987Wide
import OppermannP2.Analytic.D9CoarseVerified799
import OppermannP2.Analytic.D9CoarseVerified809
import OppermannP2.Analytic.D9CoarseVerified810
import OppermannP2.Analytic.D9CoarseVerified817
import OppermannP2.Analytic.D9CoarseVerified824
import OppermannP2.Analytic.D9CoarseVerified901
import OppermannP2.Analytic.D9CoarseVerified906
import OppermannP2.Analytic.D9CoarseVerified911
import OppermannP2.Analytic.D9CoarseVerified916
import OppermannP2.Analytic.D9CoarseVerified921
import OppermannP2.Analytic.D9CoarseVerified971Edge
import OppermannP2.Analytic.D9CoarseVerified986Edge
import OppermannP2.Analytic.D9CoarseScaled956Wide
import OppermannP2.Analytic.D9VerifiedScoreCover

namespace OppermannP2.D9Bridge800To1000

open Finset Real
open D9VerifiedScore (Band Covered covered covered_to_unbounded heightBand rootBand ofSquare)

set_option Elab.async false
set_option maxRecDepth 25000
set_option exponentiation.threshold 45000

def bands : List Band :=
  [heightBand 799 809 D9Terminal.H799.verified,
   heightBand 809 810 D9Terminal.H809.verified,
   heightBand 810 817 D9Terminal.H810.verified,
   heightBand 817 824 D9Terminal.H817.verified,
   heightBand 824 830 D9Terminal.H824.verified,
   heightBand 829 836 D9Terminal.H829.verified_through836,
   heightBand 836 843 D9Terminal.H836.verified_through843,
   heightBand 843 851 D9Terminal.H843.verified_through851,
   heightBand 851 861 D9Terminal.H851.verified_through861,
   heightBand 861 871 D9Terminal.H861.verified_through871,
   heightBand 871 882 D9Terminal.H871.verified_through882,
   heightBand 882 892 D9Terminal.H882.verified_through892,
   heightBand 892 902 D9Terminal.H892.verified_through902,
   heightBand 901 906 D9Terminal.H901.verified_through906,
   heightBand 906 911 D9Terminal.H906.verified,
   heightBand 911 916 D9Terminal.H911.verified,
   heightBand 916 921 D9Terminal.H916.verified,
   heightBand 921 926 D9Terminal.H921.verified,
   heightBand 926 941 D9Terminal.H926Wide.verified_through941,
   heightBand 941 956 D9Terminal.H941Wide.verified_through956,
   heightBand 956 971 D9Terminal.H956Wide.verified_through971,
   heightBand 971 972 D9Terminal.H971Edge.verified,
   heightBand 972 987 D9Terminal.H986Edge.verified_972_through987,
   heightBand 987 1001 D9Terminal.H987Wide.verified_through1001]

theorem covered800To1000 : Covered 3200 (4*1000) :=
  covered bands (by decide +kernel)

theorem holdsAt_of_tail
    (tail : ∀ {n : ℕ}, Nat.sqrt (2^1000) ≤ n → HoldsAt n)
    {n : ℕ} (lower : 2^3200 ≤ (n^2+2*n)^4) : HoldsAt n :=
  covered_to_unbounded covered800To1000 (by decide : 4*1000 ≤ 4*1000) tail lower

#print axioms covered800To1000
#print axioms holdsAt_of_tail

end OppermannP2.D9Bridge800To1000
