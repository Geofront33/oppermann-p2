import NoPsiA8Replay.Batch248_256
import NoPsiA8Replay.Batch480_512
import NoPsiA8Replay.Batch736_768
import NoPsiA8Replay.Batch992_1024
import NoPsiA8Replay.Batch1248_1280
import NoPsiA8Replay.Batch1504_1536
import NoPsiA8Replay.Batch1787_1792
import NoPsiA8Replay.Batch2041_2048
import NoPsiA8Replay.Batch2300_2304
import NoPsiA8Replay.Batch2550_2560
import NoPsiA8Replay.Batch2809_2816
import NoPsiA8Replay.Batch3058_3072
import NoPsiA8Replay.Batch3310_3328
import NoPsiA8Replay.Batch3565_3584
import NoPsiA8Replay.Batch3837_3840
import NoPsiA8Replay.Batch4086_4096
import NoPsiA8Replay.Batch4351_4352
import NoPsiA8Replay.Batch4584_4608
import NoPsiA8Replay.Batch4854_4864
import NoPsiA8Replay.Batch5113_5120
import NoPsiA8Replay.Batch5358_5376
import NoPsiA8Replay.Batch5614_5632
import NoPsiA8Replay.Batch5882_5888
import NoPsiA8Replay.Batch6132_6144
import NoPsiA8Replay.Batch6359_6369
import NoPsiA8Replay.Join6144
import OppermannP2.Analytic.TailA10NoPsiFinite

namespace OppermannP2.TailA8Repriced.NoFinitePsi
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
theorem allSlabs : AllSlabs := by
  refine ⟨Block1536.row240 joined1536, ?_⟩
  have rows : ∀ i : Fin 240, Certified
      (LegendreP2.ScoredSieve.Design.Slabs.lo i.val)
      (LegendreP2.ScoredSieve.Design.Slabs.hi i.val) := by
    intro i
    fin_cases i
    · exact Block1792.row0 joined1792
    · exact Block1792.row1 joined1792
    · exact Block1792.row2 joined1792
    · exact Block1792.row3 joined1792
    · exact Block1792.row4 joined1792
    · exact Block1792.row5 joined1792
    · exact Block1792.row6 joined1792
    · exact Block1792.row7 joined1792
    · exact Block1792.row8 joined1792
    · exact Block1792.row9 joined1792
    · exact Block1792.row10 joined1792
    · exact Block1792.row11 joined1792
    · exact Block1792.row12 joined1792
    · exact Block1792.row13 joined1792
    · exact Block1792.row14 joined1792
    · exact Block1792.row15 joined1792
    · exact Block1792.row16 joined1792
    · exact Block1792.row17 joined1792
    · exact Block1792.row18 joined1792
    · exact Block1792.row19 joined1792
    · exact Block1792.row20 joined1792
    · exact Block1792.row21 joined1792
    · exact Block1792.row22 joined1792
    · exact Block1792.row23 joined1792
    · exact Block2048.row24 joined2048
    · exact Block2048.row25 joined2048
    · exact Block2048.row26 joined2048
    · exact Block2048.row27 joined2048
    · exact Block2048.row28 joined2048
    · exact Block2048.row29 joined2048
    · exact Block2048.row30 joined2048
    · exact Block2048.row31 joined2048
    · exact Block2048.row32 joined2048
    · exact Block2048.row33 joined2048
    · exact Block2048.row34 joined2048
    · exact Block2048.row35 joined2048
    · exact Block2048.row36 joined2048
    · exact Block2048.row37 joined2048
    · exact Block2048.row38 joined2048
    · exact Block2048.row39 joined2048
    · exact Block2048.row40 joined2048
    · exact Block2048.row41 joined2048
    · exact Block2048.row42 joined2048
    · exact Block2048.row43 joined2048
    · exact Block2048.row44 joined2048
    · exact Block2048.row45 joined2048
    · exact Block2304.row46 joined2304
    · exact Block2304.row47 joined2304
    · exact Block2304.row48 joined2304
    · exact Block2304.row49 joined2304
    · exact Block2304.row50 joined2304
    · exact Block2304.row51 joined2304
    · exact Block2304.row52 joined2304
    · exact Block2304.row53 joined2304
    · exact Block2304.row54 joined2304
    · exact Block2304.row55 joined2304
    · exact Block2304.row56 joined2304
    · exact Block2304.row57 joined2304
    · exact Block2304.row58 joined2304
    · exact Block2304.row59 joined2304
    · exact Block2304.row60 joined2304
    · exact Block2304.row61 joined2304
    · exact Block2304.row62 joined2304
    · exact Block2304.row63 joined2304
    · exact Block2304.row64 joined2304
    · exact Block2560.row65 joined2560
    · exact Block2560.row66 joined2560
    · exact Block2560.row67 joined2560
    · exact Block2560.row68 joined2560
    · exact Block2560.row69 joined2560
    · exact Block2560.row70 joined2560
    · exact Block2560.row71 joined2560
    · exact Block2560.row72 joined2560
    · exact Block2560.row73 joined2560
    · exact Block2560.row74 joined2560
    · exact Block2560.row75 joined2560
    · exact Block2560.row76 joined2560
    · exact Block2560.row77 joined2560
    · exact Block2560.row78 joined2560
    · exact Block2560.row79 joined2560
    · exact Block2560.row80 joined2560
    · exact Block2560.row81 joined2560
    · exact Block2560.row82 joined2560
    · exact Block2816.row83 joined2816
    · exact Block2816.row84 joined2816
    · exact Block2816.row85 joined2816
    · exact Block2816.row86 joined2816
    · exact Block2816.row87 joined2816
    · exact Block2816.row88 joined2816
    · exact Block2816.row89 joined2816
    · exact Block2816.row90 joined2816
    · exact Block2816.row91 joined2816
    · exact Block2816.row92 joined2816
    · exact Block2816.row93 joined2816
    · exact Block2816.row94 joined2816
    · exact Block2816.row95 joined2816
    · exact Block2816.row96 joined2816
    · exact Block2816.row97 joined2816
    · exact Block2816.row98 joined2816
    · exact Block3072.row99 joined3072
    · exact Block3072.row100 joined3072
    · exact Block3072.row101 joined3072
    · exact Block3072.row102 joined3072
    · exact Block3072.row103 joined3072
    · exact Block3072.row104 joined3072
    · exact Block3072.row105 joined3072
    · exact Block3072.row106 joined3072
    · exact Block3072.row107 joined3072
    · exact Block3072.row108 joined3072
    · exact Block3072.row109 joined3072
    · exact Block3072.row110 joined3072
    · exact Block3072.row111 joined3072
    · exact Block3072.row112 joined3072
    · exact Block3072.row113 joined3072
    · exact Block3072.row114 joined3072
    · exact Block3328.row115 joined3328
    · exact Block3328.row116 joined3328
    · exact Block3328.row117 joined3328
    · exact Block3328.row118 joined3328
    · exact Block3328.row119 joined3328
    · exact Block3328.row120 joined3328
    · exact Block3328.row121 joined3328
    · exact Block3328.row122 joined3328
    · exact Block3328.row123 joined3328
    · exact Block3328.row124 joined3328
    · exact Block3328.row125 joined3328
    · exact Block3328.row126 joined3328
    · exact Block3328.row127 joined3328
    · exact Block3328.row128 joined3328
    · exact Block3584.row129 joined3584
    · exact Block3584.row130 joined3584
    · exact Block3584.row131 joined3584
    · exact Block3584.row132 joined3584
    · exact Block3584.row133 joined3584
    · exact Block3584.row134 joined3584
    · exact Block3584.row135 joined3584
    · exact Block3584.row136 joined3584
    · exact Block3584.row137 joined3584
    · exact Block3584.row138 joined3584
    · exact Block3584.row139 joined3584
    · exact Block3584.row140 joined3584
    · exact Block3584.row141 joined3584
    · exact Block3840.row142 joined3840
    · exact Block3840.row143 joined3840
    · exact Block3840.row144 joined3840
    · exact Block3840.row145 joined3840
    · exact Block3840.row146 joined3840
    · exact Block3840.row147 joined3840
    · exact Block3840.row148 joined3840
    · exact Block3840.row149 joined3840
    · exact Block3840.row150 joined3840
    · exact Block3840.row151 joined3840
    · exact Block3840.row152 joined3840
    · exact Block3840.row153 joined3840
    · exact Block4096.row154 joined4096
    · exact Block4096.row155 joined4096
    · exact Block4096.row156 joined4096
    · exact Block4096.row157 joined4096
    · exact Block4096.row158 joined4096
    · exact Block4096.row159 joined4096
    · exact Block4096.row160 joined4096
    · exact Block4096.row161 joined4096
    · exact Block4096.row162 joined4096
    · exact Block4096.row163 joined4096
    · exact Block4096.row164 joined4096
    · exact Block4096.row165 joined4096
    · exact Block4352.row166 joined4352
    · exact Block4352.row167 joined4352
    · exact Block4352.row168 joined4352
    · exact Block4352.row169 joined4352
    · exact Block4352.row170 joined4352
    · exact Block4352.row171 joined4352
    · exact Block4352.row172 joined4352
    · exact Block4352.row173 joined4352
    · exact Block4352.row174 joined4352
    · exact Block4352.row175 joined4352
    · exact Block4352.row176 joined4352
    · exact Block4608.row177 joined4608
    · exact Block4608.row178 joined4608
    · exact Block4608.row179 joined4608
    · exact Block4608.row180 joined4608
    · exact Block4608.row181 joined4608
    · exact Block4608.row182 joined4608
    · exact Block4608.row183 joined4608
    · exact Block4608.row184 joined4608
    · exact Block4608.row185 joined4608
    · exact Block4608.row186 joined4608
    · exact Block4864.row187 joined4864
    · exact Block4864.row188 joined4864
    · exact Block4864.row189 joined4864
    · exact Block4864.row190 joined4864
    · exact Block4864.row191 joined4864
    · exact Block4864.row192 joined4864
    · exact Block4864.row193 joined4864
    · exact Block4864.row194 joined4864
    · exact Block4864.row195 joined4864
    · exact Block4864.row196 joined4864
    · exact Block5120.row197 joined5120
    · exact Block5120.row198 joined5120
    · exact Block5120.row199 joined5120
    · exact Block5120.row200 joined5120
    · exact Block5120.row201 joined5120
    · exact Block5120.row202 joined5120
    · exact Block5120.row203 joined5120
    · exact Block5120.row204 joined5120
    · exact Block5120.row205 joined5120
    · exact Block5376.row206 joined5376
    · exact Block5376.row207 joined5376
    · exact Block5376.row208 joined5376
    · exact Block5376.row209 joined5376
    · exact Block5376.row210 joined5376
    · exact Block5376.row211 joined5376
    · exact Block5376.row212 joined5376
    · exact Block5376.row213 joined5376
    · exact Block5376.row214 joined5376
    · exact Block5632.row215 joined5632
    · exact Block5632.row216 joined5632
    · exact Block5632.row217 joined5632
    · exact Block5632.row218 joined5632
    · exact Block5632.row219 joined5632
    · exact Block5632.row220 joined5632
    · exact Block5632.row221 joined5632
    · exact Block5632.row222 joined5632
    · exact Block5632.row223 joined5632
    · exact Block5888.row224 joined5888
    · exact Block5888.row225 joined5888
    · exact Block5888.row226 joined5888
    · exact Block5888.row227 joined5888
    · exact Block5888.row228 joined5888
    · exact Block5888.row229 joined5888
    · exact Block5888.row230 joined5888
    · exact Block5888.row231 joined5888
    · exact Block6144.row232 joined6144
    · exact Block6144.row233 joined6144
    · exact Block6144.row234 joined6144
    · exact Block6144.row235 joined6144
    · exact Block6144.row236 joined6144
    · exact Block6144.row237 joined6144
    · exact Block6144.row238 joined6144
    · exact Block6144.row239 joined6144
  exact fun i hi => rows ⟨i,hi⟩
theorem explicit_band_verified {n : ℕ}
    (lo : 4952*10^537≤n) (hi : n<4*10^1932) : OppermannP2.HoldsAt n :=
  explicit_band allSlabs lo hi
#print axioms allSlabs
#print axioms explicit_band_verified
end OppermannP2.TailA8Repriced.NoFinitePsi
