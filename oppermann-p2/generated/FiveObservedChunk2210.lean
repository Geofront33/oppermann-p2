import OppermannP2.HalfTerminalFiveObservedAssembly
import Through2164
import Through2166
import Through2168
import Through2170
import Through2172
import Through2174
import Through2176
import Through2178
import Through2180
import Through2182
import Through2184
import Through2186
import Through2188
import Through2190
import Through2192
import Through2194
import Through2196
import Through2198
import Through2200
import Through2202
import Through2204
import Through2206
import Through2208
import Through2210
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk2210

private noncomputable def Through2164Caps : ℕ → Limits
  | 2162 => FivePackedReplay.Through2164.caps2162
  | 2163 => FivePackedReplay.Through2164.caps2163
  | _ => ⟨0, 0⟩

private theorem Through2164Agreement (i : ℕ) (lower : 2162 ≤ i) (upper : i < 2164) :
    FivePackedReplay.Through2164.observe i = (Through2164Caps i).check := by
  have whereAt : i = 2162 ∨ i = 2163 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2164Segment : ObservedSegment Through2164Caps 2162 2164 FivePackedReplay.Through2164.initial FivePackedReplay.Through2164.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2164.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2164.replay Through2164Agreement

private noncomputable def Through2166Caps : ℕ → Limits
  | 2164 => FivePackedReplay.Through2166.caps2164
  | 2165 => FivePackedReplay.Through2166.caps2165
  | _ => ⟨0, 0⟩

private theorem Through2166Agreement (i : ℕ) (lower : 2164 ≤ i) (upper : i < 2166) :
    FivePackedReplay.Through2166.observe i = (Through2166Caps i).check := by
  have whereAt : i = 2164 ∨ i = 2165 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2166Segment : ObservedSegment Through2166Caps 2164 2166 FivePackedReplay.Through2166.initial FivePackedReplay.Through2166.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2166.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2166.replay Through2166Agreement

private noncomputable def Through2168Caps : ℕ → Limits
  | 2166 => FivePackedReplay.Through2168.caps2166
  | 2167 => FivePackedReplay.Through2168.caps2167
  | _ => ⟨0, 0⟩

private theorem Through2168Agreement (i : ℕ) (lower : 2166 ≤ i) (upper : i < 2168) :
    FivePackedReplay.Through2168.observe i = (Through2168Caps i).check := by
  have whereAt : i = 2166 ∨ i = 2167 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2168Segment : ObservedSegment Through2168Caps 2166 2168 FivePackedReplay.Through2168.initial FivePackedReplay.Through2168.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2168.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2168.replay Through2168Agreement

private noncomputable def Through2170Caps : ℕ → Limits
  | 2168 => FivePackedReplay.Through2170.caps2168
  | 2169 => FivePackedReplay.Through2170.caps2169
  | _ => ⟨0, 0⟩

private theorem Through2170Agreement (i : ℕ) (lower : 2168 ≤ i) (upper : i < 2170) :
    FivePackedReplay.Through2170.observe i = (Through2170Caps i).check := by
  have whereAt : i = 2168 ∨ i = 2169 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2170Segment : ObservedSegment Through2170Caps 2168 2170 FivePackedReplay.Through2170.initial FivePackedReplay.Through2170.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2170.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2170.replay Through2170Agreement

private noncomputable def Through2172Caps : ℕ → Limits
  | 2170 => FivePackedReplay.Through2172.caps2170
  | 2171 => FivePackedReplay.Through2172.caps2171
  | _ => ⟨0, 0⟩

private theorem Through2172Agreement (i : ℕ) (lower : 2170 ≤ i) (upper : i < 2172) :
    FivePackedReplay.Through2172.observe i = (Through2172Caps i).check := by
  have whereAt : i = 2170 ∨ i = 2171 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2172Segment : ObservedSegment Through2172Caps 2170 2172 FivePackedReplay.Through2172.initial FivePackedReplay.Through2172.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2172.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2172.replay Through2172Agreement

private noncomputable def Through2174Caps : ℕ → Limits
  | 2172 => FivePackedReplay.Through2174.caps2172
  | 2173 => FivePackedReplay.Through2174.caps2173
  | _ => ⟨0, 0⟩

private theorem Through2174Agreement (i : ℕ) (lower : 2172 ≤ i) (upper : i < 2174) :
    FivePackedReplay.Through2174.observe i = (Through2174Caps i).check := by
  have whereAt : i = 2172 ∨ i = 2173 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2174Segment : ObservedSegment Through2174Caps 2172 2174 FivePackedReplay.Through2174.initial FivePackedReplay.Through2174.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2174.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2174.replay Through2174Agreement

private noncomputable def Through2176Caps : ℕ → Limits
  | 2174 => FivePackedReplay.Through2176.caps2174
  | 2175 => FivePackedReplay.Through2176.caps2175
  | _ => ⟨0, 0⟩

private theorem Through2176Agreement (i : ℕ) (lower : 2174 ≤ i) (upper : i < 2176) :
    FivePackedReplay.Through2176.observe i = (Through2176Caps i).check := by
  have whereAt : i = 2174 ∨ i = 2175 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2176Segment : ObservedSegment Through2176Caps 2174 2176 FivePackedReplay.Through2176.initial FivePackedReplay.Through2176.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2176.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2176.replay Through2176Agreement

private noncomputable def Through2178Caps : ℕ → Limits
  | 2176 => FivePackedReplay.Through2178.caps2176
  | 2177 => FivePackedReplay.Through2178.caps2177
  | _ => ⟨0, 0⟩

private theorem Through2178Agreement (i : ℕ) (lower : 2176 ≤ i) (upper : i < 2178) :
    FivePackedReplay.Through2178.observe i = (Through2178Caps i).check := by
  have whereAt : i = 2176 ∨ i = 2177 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2178Segment : ObservedSegment Through2178Caps 2176 2178 FivePackedReplay.Through2178.initial FivePackedReplay.Through2178.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2178.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2178.replay Through2178Agreement

private noncomputable def Through2180Caps : ℕ → Limits
  | 2178 => FivePackedReplay.Through2180.caps2178
  | 2179 => FivePackedReplay.Through2180.caps2179
  | _ => ⟨0, 0⟩

private theorem Through2180Agreement (i : ℕ) (lower : 2178 ≤ i) (upper : i < 2180) :
    FivePackedReplay.Through2180.observe i = (Through2180Caps i).check := by
  have whereAt : i = 2178 ∨ i = 2179 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2180Segment : ObservedSegment Through2180Caps 2178 2180 FivePackedReplay.Through2180.initial FivePackedReplay.Through2180.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2180.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2180.replay Through2180Agreement

private noncomputable def Through2182Caps : ℕ → Limits
  | 2180 => FivePackedReplay.Through2182.caps2180
  | 2181 => FivePackedReplay.Through2182.caps2181
  | _ => ⟨0, 0⟩

private theorem Through2182Agreement (i : ℕ) (lower : 2180 ≤ i) (upper : i < 2182) :
    FivePackedReplay.Through2182.observe i = (Through2182Caps i).check := by
  have whereAt : i = 2180 ∨ i = 2181 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2182Segment : ObservedSegment Through2182Caps 2180 2182 FivePackedReplay.Through2182.initial FivePackedReplay.Through2182.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2182.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2182.replay Through2182Agreement

private noncomputable def Through2184Caps : ℕ → Limits
  | 2182 => FivePackedReplay.Through2184.caps2182
  | 2183 => FivePackedReplay.Through2184.caps2183
  | _ => ⟨0, 0⟩

private theorem Through2184Agreement (i : ℕ) (lower : 2182 ≤ i) (upper : i < 2184) :
    FivePackedReplay.Through2184.observe i = (Through2184Caps i).check := by
  have whereAt : i = 2182 ∨ i = 2183 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2184Segment : ObservedSegment Through2184Caps 2182 2184 FivePackedReplay.Through2184.initial FivePackedReplay.Through2184.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2184.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2184.replay Through2184Agreement

private noncomputable def Through2186Caps : ℕ → Limits
  | 2184 => FivePackedReplay.Through2186.caps2184
  | 2185 => FivePackedReplay.Through2186.caps2185
  | _ => ⟨0, 0⟩

private theorem Through2186Agreement (i : ℕ) (lower : 2184 ≤ i) (upper : i < 2186) :
    FivePackedReplay.Through2186.observe i = (Through2186Caps i).check := by
  have whereAt : i = 2184 ∨ i = 2185 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2186Segment : ObservedSegment Through2186Caps 2184 2186 FivePackedReplay.Through2186.initial FivePackedReplay.Through2186.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2186.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2186.replay Through2186Agreement

private noncomputable def Through2188Caps : ℕ → Limits
  | 2186 => FivePackedReplay.Through2188.caps2186
  | 2187 => FivePackedReplay.Through2188.caps2187
  | _ => ⟨0, 0⟩

private theorem Through2188Agreement (i : ℕ) (lower : 2186 ≤ i) (upper : i < 2188) :
    FivePackedReplay.Through2188.observe i = (Through2188Caps i).check := by
  have whereAt : i = 2186 ∨ i = 2187 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2188Segment : ObservedSegment Through2188Caps 2186 2188 FivePackedReplay.Through2188.initial FivePackedReplay.Through2188.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2188.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2188.replay Through2188Agreement

private noncomputable def Through2190Caps : ℕ → Limits
  | 2188 => FivePackedReplay.Through2190.caps2188
  | 2189 => FivePackedReplay.Through2190.caps2189
  | _ => ⟨0, 0⟩

private theorem Through2190Agreement (i : ℕ) (lower : 2188 ≤ i) (upper : i < 2190) :
    FivePackedReplay.Through2190.observe i = (Through2190Caps i).check := by
  have whereAt : i = 2188 ∨ i = 2189 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2190Segment : ObservedSegment Through2190Caps 2188 2190 FivePackedReplay.Through2190.initial FivePackedReplay.Through2190.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2190.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2190.replay Through2190Agreement

private noncomputable def Through2192Caps : ℕ → Limits
  | 2190 => FivePackedReplay.Through2192.caps2190
  | 2191 => FivePackedReplay.Through2192.caps2191
  | _ => ⟨0, 0⟩

private theorem Through2192Agreement (i : ℕ) (lower : 2190 ≤ i) (upper : i < 2192) :
    FivePackedReplay.Through2192.observe i = (Through2192Caps i).check := by
  have whereAt : i = 2190 ∨ i = 2191 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2192Segment : ObservedSegment Through2192Caps 2190 2192 FivePackedReplay.Through2192.initial FivePackedReplay.Through2192.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2192.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2192.replay Through2192Agreement

private noncomputable def Through2194Caps : ℕ → Limits
  | 2192 => FivePackedReplay.Through2194.caps2192
  | 2193 => FivePackedReplay.Through2194.caps2193
  | _ => ⟨0, 0⟩

private theorem Through2194Agreement (i : ℕ) (lower : 2192 ≤ i) (upper : i < 2194) :
    FivePackedReplay.Through2194.observe i = (Through2194Caps i).check := by
  have whereAt : i = 2192 ∨ i = 2193 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2194Segment : ObservedSegment Through2194Caps 2192 2194 FivePackedReplay.Through2194.initial FivePackedReplay.Through2194.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2194.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2194.replay Through2194Agreement

private noncomputable def Through2196Caps : ℕ → Limits
  | 2194 => FivePackedReplay.Through2196.caps2194
  | 2195 => FivePackedReplay.Through2196.caps2195
  | _ => ⟨0, 0⟩

private theorem Through2196Agreement (i : ℕ) (lower : 2194 ≤ i) (upper : i < 2196) :
    FivePackedReplay.Through2196.observe i = (Through2196Caps i).check := by
  have whereAt : i = 2194 ∨ i = 2195 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2196Segment : ObservedSegment Through2196Caps 2194 2196 FivePackedReplay.Through2196.initial FivePackedReplay.Through2196.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2196.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2196.replay Through2196Agreement

private noncomputable def Through2198Caps : ℕ → Limits
  | 2196 => FivePackedReplay.Through2198.caps2196
  | 2197 => FivePackedReplay.Through2198.caps2197
  | _ => ⟨0, 0⟩

private theorem Through2198Agreement (i : ℕ) (lower : 2196 ≤ i) (upper : i < 2198) :
    FivePackedReplay.Through2198.observe i = (Through2198Caps i).check := by
  have whereAt : i = 2196 ∨ i = 2197 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2198Segment : ObservedSegment Through2198Caps 2196 2198 FivePackedReplay.Through2198.initial FivePackedReplay.Through2198.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2198.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2198.replay Through2198Agreement

private noncomputable def Through2200Caps : ℕ → Limits
  | 2198 => FivePackedReplay.Through2200.caps2198
  | 2199 => FivePackedReplay.Through2200.caps2199
  | _ => ⟨0, 0⟩

private theorem Through2200Agreement (i : ℕ) (lower : 2198 ≤ i) (upper : i < 2200) :
    FivePackedReplay.Through2200.observe i = (Through2200Caps i).check := by
  have whereAt : i = 2198 ∨ i = 2199 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2200Segment : ObservedSegment Through2200Caps 2198 2200 FivePackedReplay.Through2200.initial FivePackedReplay.Through2200.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2200.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2200.replay Through2200Agreement

private noncomputable def Through2202Caps : ℕ → Limits
  | 2200 => FivePackedReplay.Through2202.caps2200
  | 2201 => FivePackedReplay.Through2202.caps2201
  | _ => ⟨0, 0⟩

private theorem Through2202Agreement (i : ℕ) (lower : 2200 ≤ i) (upper : i < 2202) :
    FivePackedReplay.Through2202.observe i = (Through2202Caps i).check := by
  have whereAt : i = 2200 ∨ i = 2201 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2202Segment : ObservedSegment Through2202Caps 2200 2202 FivePackedReplay.Through2202.initial FivePackedReplay.Through2202.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2202.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2202.replay Through2202Agreement

private noncomputable def Through2204Caps : ℕ → Limits
  | 2202 => FivePackedReplay.Through2204.caps2202
  | 2203 => FivePackedReplay.Through2204.caps2203
  | _ => ⟨0, 0⟩

private theorem Through2204Agreement (i : ℕ) (lower : 2202 ≤ i) (upper : i < 2204) :
    FivePackedReplay.Through2204.observe i = (Through2204Caps i).check := by
  have whereAt : i = 2202 ∨ i = 2203 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2204Segment : ObservedSegment Through2204Caps 2202 2204 FivePackedReplay.Through2204.initial FivePackedReplay.Through2204.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2204.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2204.replay Through2204Agreement

private noncomputable def Through2206Caps : ℕ → Limits
  | 2204 => FivePackedReplay.Through2206.caps2204
  | 2205 => FivePackedReplay.Through2206.caps2205
  | _ => ⟨0, 0⟩

private theorem Through2206Agreement (i : ℕ) (lower : 2204 ≤ i) (upper : i < 2206) :
    FivePackedReplay.Through2206.observe i = (Through2206Caps i).check := by
  have whereAt : i = 2204 ∨ i = 2205 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2206Segment : ObservedSegment Through2206Caps 2204 2206 FivePackedReplay.Through2206.initial FivePackedReplay.Through2206.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2206.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2206.replay Through2206Agreement

private noncomputable def Through2208Caps : ℕ → Limits
  | 2206 => FivePackedReplay.Through2208.caps2206
  | 2207 => FivePackedReplay.Through2208.caps2207
  | _ => ⟨0, 0⟩

private theorem Through2208Agreement (i : ℕ) (lower : 2206 ≤ i) (upper : i < 2208) :
    FivePackedReplay.Through2208.observe i = (Through2208Caps i).check := by
  have whereAt : i = 2206 ∨ i = 2207 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2208Segment : ObservedSegment Through2208Caps 2206 2208 FivePackedReplay.Through2208.initial FivePackedReplay.Through2208.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2208.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2208.replay Through2208Agreement

private noncomputable def Through2210Caps : ℕ → Limits
  | 2208 => FivePackedReplay.Through2210.caps2208
  | 2209 => FivePackedReplay.Through2210.caps2209
  | _ => ⟨0, 0⟩

private theorem Through2210Agreement (i : ℕ) (lower : 2208 ≤ i) (upper : i < 2210) :
    FivePackedReplay.Through2210.observe i = (Through2210Caps i).check := by
  have whereAt : i = 2208 ∨ i = 2209 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2210Segment : ObservedSegment Through2210Caps 2208 2210 FivePackedReplay.Through2210.initial FivePackedReplay.Through2210.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2210.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2210.replay Through2210Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 2186 (splitLimits 2174 (splitLimits 2168 (splitLimits 2164 Through2164Caps (splitLimits 2166 Through2166Caps Through2168Caps)) (splitLimits 2170 Through2170Caps (splitLimits 2172 Through2172Caps Through2174Caps))) (splitLimits 2180 (splitLimits 2176 Through2176Caps (splitLimits 2178 Through2178Caps Through2180Caps)) (splitLimits 2182 Through2182Caps (splitLimits 2184 Through2184Caps Through2186Caps)))) (splitLimits 2198 (splitLimits 2192 (splitLimits 2188 Through2188Caps (splitLimits 2190 Through2190Caps Through2192Caps)) (splitLimits 2194 Through2194Caps (splitLimits 2196 Through2196Caps Through2198Caps))) (splitLimits 2204 (splitLimits 2200 Through2200Caps (splitLimits 2202 Through2202Caps Through2204Caps)) (splitLimits 2206 Through2206Caps (splitLimits 2208 Through2208Caps Through2210Caps)))))

theorem segment : ObservedSegment limits 2162 2210
    FivePackedReplay.Through2164.initial FivePackedReplay.Through2210.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through2164Segment (ObservedSegment.join Through2166Segment Through2168Segment)) (ObservedSegment.join Through2170Segment (ObservedSegment.join Through2172Segment Through2174Segment))) (ObservedSegment.join (ObservedSegment.join Through2176Segment (ObservedSegment.join Through2178Segment Through2180Segment)) (ObservedSegment.join Through2182Segment (ObservedSegment.join Through2184Segment Through2186Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through2188Segment (ObservedSegment.join Through2190Segment Through2192Segment)) (ObservedSegment.join Through2194Segment (ObservedSegment.join Through2196Segment Through2198Segment))) (ObservedSegment.join (ObservedSegment.join Through2200Segment (ObservedSegment.join Through2202Segment Through2204Segment)) (ObservedSegment.join Through2206Segment (ObservedSegment.join Through2208Segment Through2210Segment)))))

end FiveObservedChunk2210
