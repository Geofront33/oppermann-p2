import OppermannP2.HalfTerminalQuadraticRebate800HardProgram
import OppermannP2.FiniteTerminalHard.Through2816

/-! The early part of the ordinary replay coincides with the previously
verified unit-width hard calculation. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough1216

open HardReplay

set_option Elab.async false
set_option maxRecDepth 60000

noncomputable abbrev output := Through2816.output

private theorem through1664 : scan 1600 64 Through1600.output = some Through1664.output :=
  Through1664.checked

private theorem through1728 : scan 1600 128 Through1600.output = some Through1728.output :=
  @scan_join 1600 64 64 Through1600.output Through1664.output Through1728.output
    through1664 Through1728.checked

private theorem through1792 : scan 1600 192 Through1600.output = some Through1792.output :=
  @scan_join 1600 128 64 Through1600.output Through1728.output Through1792.output
    through1728 Through1792.checked

private theorem through1856 : scan 1600 256 Through1600.output = some Through1856.output :=
  @scan_join 1600 192 64 Through1600.output Through1792.output Through1856.output
    through1792 Through1856.checked

private theorem through1920 : scan 1600 320 Through1600.output = some Through1920.output :=
  @scan_join 1600 256 64 Through1600.output Through1856.output Through1920.output
    through1856 Through1920.checked

private theorem through1984 : scan 1600 384 Through1600.output = some Through1984.output :=
  @scan_join 1600 320 64 Through1600.output Through1920.output Through1984.output
    through1920 Through1984.checked

private theorem through2048 : scan 1600 448 Through1600.output = some Through2048.output :=
  @scan_join 1600 384 64 Through1600.output Through1984.output Through2048.output
    through1984 Through2048.checked

private theorem through2112 : scan 1600 512 Through1600.output = some Through2112.output :=
  @scan_join 1600 448 64 Through1600.output Through2048.output Through2112.output
    through2048 Through2112.checked

private theorem through2176 : scan 1600 576 Through1600.output = some Through2176.output :=
  @scan_join 1600 512 64 Through1600.output Through2112.output Through2176.output
    through2112 Through2176.checked

private theorem through2240 : scan 1600 640 Through1600.output = some Through2240.output :=
  @scan_join 1600 576 64 Through1600.output Through2176.output Through2240.output
    through2176 Through2240.checked

private theorem through2304 : scan 1600 704 Through1600.output = some Through2304.output :=
  @scan_join 1600 640 64 Through1600.output Through2240.output Through2304.output
    through2240 Through2304.checked

private theorem through2368 : scan 1600 768 Through1600.output = some Through2368.output :=
  @scan_join 1600 704 64 Through1600.output Through2304.output Through2368.output
    through2304 Through2368.checked

private theorem through2432 : scan 1600 832 Through1600.output = some Through2432.output :=
  @scan_join 1600 768 64 Through1600.output Through2368.output Through2432.output
    through2368 Through2432.checked

private theorem through2496 : scan 1600 896 Through1600.output = some Through2496.output :=
  @scan_join 1600 832 64 Through1600.output Through2432.output Through2496.output
    through2432 Through2496.checked

private theorem through2560 : scan 1600 960 Through1600.output = some Through2560.output :=
  @scan_join 1600 896 64 Through1600.output Through2496.output Through2560.output
    through2496 Through2560.checked

private theorem through2624 : scan 1600 1024 Through1600.output = some Through2624.output :=
  @scan_join 1600 960 64 Through1600.output Through2560.output Through2624.output
    through2560 Through2624.checked

private theorem through2688 : scan 1600 1088 Through1600.output = some Through2688.output :=
  @scan_join 1600 1024 64 Through1600.output Through2624.output Through2688.output
    through2624 Through2688.checked

private theorem through2752 : scan 1600 1152 Through1600.output = some Through2752.output :=
  @scan_join 1600 1088 64 Through1600.output Through2688.output Through2752.output
    through2688 Through2752.checked

private theorem through2816 : scan 1600 1216 Through1600.output = some Through2816.output :=
  @scan_join 1600 1152 64 Through1600.output Through2752.output Through2816.output
    through2752 Through2816.checked

theorem packed : packedHardScan 0 1216 Through1600.output = some output := by
  rw [packedHardScan_exact (by decide)]
  exact through2816

theorem agrees : HardAgrees 1216 output :=
  ordinaryHard_scan (first:=0) (length:=1216) (by decide)
    (fun j _ => ordinary_active j) ordinaryHard_seed through2816

#print axioms agrees

end OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough1216
