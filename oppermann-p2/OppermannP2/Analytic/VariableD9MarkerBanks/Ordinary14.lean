import OppermannP2.Analytic.VariableD9MarkerBanks.Basic

namespace OppermannP2.VariableD9MarkerBanks.Ordinary14

open AdaptiveD9VariableOrders.Marker (mask)
open AdaptivePackedAdvance (advance_join)
open HalfTable.Packed (Rows)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option exponentiation.threshold 10000000

checkAdaptivePacked% 1001, 190, 8, (mask 1001), ordinaryCoefficients, profileKind, (ordinarySeed 14)
checkD9Tail% 1001, 190, 215, 1, (mask 1001), ordinaryCoefficients, profileKind, row190

noncomputable def words (z : ℕ) : Rows := (#[row190, row191, row192, row193, row194, row195, row196, row197, row198, row199, row200, row201, row202, row203, row204, row205, row206, row207, row208, row209, row210, row211, row212, row213, row214, row215])[z-190]?.getD (0,0)

noncomputable def lane : Lane 1001 ordinaryCoefficients profileKind (ordinarySeed 14) where
  words := words
  checked := by
    intro z lo hi
    interval_cases z
    · exact replay_checked
    · exact advance_join 1001 (mask 1001) ordinaryCoefficients profileKind
        0 190 1 (ordinarySeed 14) row190 row191 replay_checked through191
    · exact advance_join 1001 (mask 1001) ordinaryCoefficients profileKind
        0 190 2 (ordinarySeed 14) row190 row192 replay_checked through192
    · exact advance_join 1001 (mask 1001) ordinaryCoefficients profileKind
        0 190 3 (ordinarySeed 14) row190 row193 replay_checked through193
    · exact advance_join 1001 (mask 1001) ordinaryCoefficients profileKind
        0 190 4 (ordinarySeed 14) row190 row194 replay_checked through194
    · exact advance_join 1001 (mask 1001) ordinaryCoefficients profileKind
        0 190 5 (ordinarySeed 14) row190 row195 replay_checked through195
    · exact advance_join 1001 (mask 1001) ordinaryCoefficients profileKind
        0 190 6 (ordinarySeed 14) row190 row196 replay_checked through196
    · exact advance_join 1001 (mask 1001) ordinaryCoefficients profileKind
        0 190 7 (ordinarySeed 14) row190 row197 replay_checked through197
    · exact advance_join 1001 (mask 1001) ordinaryCoefficients profileKind
        0 190 8 (ordinarySeed 14) row190 row198 replay_checked through198
    · exact advance_join 1001 (mask 1001) ordinaryCoefficients profileKind
        0 190 9 (ordinarySeed 14) row190 row199 replay_checked through199
    · exact advance_join 1001 (mask 1001) ordinaryCoefficients profileKind
        0 190 10 (ordinarySeed 14) row190 row200 replay_checked through200
    · exact advance_join 1001 (mask 1001) ordinaryCoefficients profileKind
        0 190 11 (ordinarySeed 14) row190 row201 replay_checked through201
    · exact advance_join 1001 (mask 1001) ordinaryCoefficients profileKind
        0 190 12 (ordinarySeed 14) row190 row202 replay_checked through202
    · exact advance_join 1001 (mask 1001) ordinaryCoefficients profileKind
        0 190 13 (ordinarySeed 14) row190 row203 replay_checked through203
    · exact advance_join 1001 (mask 1001) ordinaryCoefficients profileKind
        0 190 14 (ordinarySeed 14) row190 row204 replay_checked through204
    · exact advance_join 1001 (mask 1001) ordinaryCoefficients profileKind
        0 190 15 (ordinarySeed 14) row190 row205 replay_checked through205
    · exact advance_join 1001 (mask 1001) ordinaryCoefficients profileKind
        0 190 16 (ordinarySeed 14) row190 row206 replay_checked through206
    · exact advance_join 1001 (mask 1001) ordinaryCoefficients profileKind
        0 190 17 (ordinarySeed 14) row190 row207 replay_checked through207
    · exact advance_join 1001 (mask 1001) ordinaryCoefficients profileKind
        0 190 18 (ordinarySeed 14) row190 row208 replay_checked through208
    · exact advance_join 1001 (mask 1001) ordinaryCoefficients profileKind
        0 190 19 (ordinarySeed 14) row190 row209 replay_checked through209
    · exact advance_join 1001 (mask 1001) ordinaryCoefficients profileKind
        0 190 20 (ordinarySeed 14) row190 row210 replay_checked through210
    · exact advance_join 1001 (mask 1001) ordinaryCoefficients profileKind
        0 190 21 (ordinarySeed 14) row190 row211 replay_checked through211
    · exact advance_join 1001 (mask 1001) ordinaryCoefficients profileKind
        0 190 22 (ordinarySeed 14) row190 row212 replay_checked through212
    · exact advance_join 1001 (mask 1001) ordinaryCoefficients profileKind
        0 190 23 (ordinarySeed 14) row190 row213 replay_checked through213
    · exact advance_join 1001 (mask 1001) ordinaryCoefficients profileKind
        0 190 24 (ordinarySeed 14) row190 row214 replay_checked through214
    · exact advance_join 1001 (mask 1001) ordinaryCoefficients profileKind
        0 190 25 (ordinarySeed 14) row190 row215 replay_checked through215

end OppermannP2.VariableD9MarkerBanks.Ordinary14
