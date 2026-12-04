import OppermannP2.InitialCertificate.Primorial

namespace OppermannP2.InitialCertificate.Primorial

open LegendreP2.Initial

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 9000000

certifyPrimorial% 19
certifyPrimorial% 20
certifyPrimorial% 21
certifyPrimorial% 22

macro "frontierWindow% " k:num source:term : term =>
  `(OppermannP2.InitialCertificate.Primorial.verify_window _ _ _ $k (primorialValue% $k)
    (primeGapTree% $source) (primeGapInverse% $source) (primorialIdentity% $k)
    (by decide) (by decide) (Nat.sqrt_lt'.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel))

end OppermannP2.InitialCertificate.Primorial
