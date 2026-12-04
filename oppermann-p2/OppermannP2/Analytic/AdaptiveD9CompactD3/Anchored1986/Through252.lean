import OppermannP2.Analytic.AdaptiveD9CompactD3.Anchored1986.Through193

/-! Physical lower and upper lanes at the later pair tile cutoffs. -/

namespace OppermannP2.HalfTable.Packed.AdaptiveD9CompactD3.Anchored1986.Through252

open Finset

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option trace.Oppermann.packedD3 true

checkPackedQuarterStrideStage% 1000, 193, 59, 1, Through193.output

private noncomputable def rows : Array Rows :=
  #[Through193.output,row1,row2,row3,row4,row5,
    row6,row7,row8,row9,row10,row11,
    row12,row13,row14,row15,row16,row17,
    row18,row19,row20,row21,row22,row23,
    row24,row25,row26,row27,row28,row29,
    row30,row31,row32,row33,row34,row35,
    row36,row37,row38,row39,row40,row41,
    row42,row43,row44,row45,row46,row47,
    row48,row49,row50,row51,row52,row53,
    row54,row55,row56,row57,row58,output]

noncomputable def tables (v : ℕ) : Table := expandQuarter (rows[v-193]?.getD (0,0))

private theorem run_at {v : ℕ} (lo : 193 ≤ v) (hi : v ≤ 252) :
    runQuarter4 1000 193 (v-193) Through193.output = some (rows[v-193]?.getD (0,0)) := by
  interval_cases v
  · rfl
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
  · exact checked26
  · exact checked27
  · exact checked28
  · exact checked29
  · exact checked30
  · exact checked31
  · exact checked32
  · exact checked33
  · exact checked34
  · exact checked35
  · exact checked36
  · exact checked37
  · exact checked38
  · exact checked39
  · exact checked40
  · exact checked41
  · exact checked42
  · exact checked43
  · exact checked44
  · exact checked45
  · exact checked46
  · exact checked47
  · exact checked48
  · exact checked49
  · exact checked50
  · exact checked51
  · exact checked52
  · exact checked53
  · exact checked54
  · exact checked55
  · exact checked56
  · exact checked57
  · exact checked58
  · exact checked

theorem sound {n A : ℕ} (hn : 2^48 ≤ n) (height : 2^1986 ≤ ((n+1)^2-1)^4)
    (v : ℕ) (fit : v ∈ Icc 193 252) : Bounds 0 n A 3997 (quarterPrefix v) (tables v) := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp fit
  have auxiliary := runQuarter4_sound (by decide : 88 ≤ 193)
    (Through193.sound (A:=A) hn height) (run_at lo hi)
  simpa only [Nat.add_sub_of_le lo,tables] using auxiliary

#print axioms sound

end OppermannP2.HalfTable.Packed.AdaptiveD9CompactD3.Anchored1986.Through252
