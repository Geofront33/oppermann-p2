import OppermannP2.Analytic.AdaptivePairSpatialData

namespace OppermannP2.AdaptivePairSpatialData

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

private theorem chunk_at {start count i : ℕ}
    (checked : ∀ t : Fin count, entry_ok (start+t.val))
    (lo : start ≤ i) (hi : i < start+count) : entry_ok i := by
  simpa only [Nat.add_sub_of_le lo] using checked ⟨i-start,by omega⟩

private theorem checked000 : ∀ t : Fin 32, entry_ok (0+t.val) := by decide +kernel
private theorem checked032 : ∀ t : Fin 32, entry_ok (32+t.val) := by decide +kernel
private theorem checked064 : ∀ t : Fin 32, entry_ok (64+t.val) := by decide +kernel
private theorem checked096 : ∀ t : Fin 32, entry_ok (96+t.val) := by decide +kernel
private theorem checked128 : ∀ t : Fin 32, entry_ok (128+t.val) := by decide +kernel
private theorem checked160 : ∀ t : Fin 32, entry_ok (160+t.val) := by decide +kernel
private theorem checked192 : ∀ t : Fin 32, entry_ok (192+t.val) := by decide +kernel
private theorem checked224 : ∀ t : Fin 32, entry_ok (224+t.val) := by decide +kernel
private theorem checked256 : ∀ t : Fin 32, entry_ok (256+t.val) := by decide +kernel
private theorem checked288 : ∀ t : Fin 32, entry_ok (288+t.val) := by decide +kernel
private theorem checked320 : ∀ t : Fin 32, entry_ok (320+t.val) := by decide +kernel
private theorem checked352 : ∀ t : Fin 32, entry_ok (352+t.val) := by decide +kernel
private theorem checked384 : ∀ t : Fin 32, entry_ok (384+t.val) := by decide +kernel
private theorem checked416 : ∀ t : Fin 32, entry_ok (416+t.val) := by decide +kernel
private theorem checked448 : ∀ t : Fin 32, entry_ok (448+t.val) := by decide +kernel
private theorem checked480 : ∀ t : Fin 32, entry_ok (480+t.val) := by decide +kernel
private theorem checked512 : ∀ t : Fin 32, entry_ok (512+t.val) := by decide +kernel
private theorem checked544 : ∀ t : Fin 32, entry_ok (544+t.val) := by decide +kernel
private theorem checked576 : ∀ t : Fin 32, entry_ok (576+t.val) := by decide +kernel
private theorem checked608 : ∀ t : Fin 6, entry_ok (608+t.val) := by decide +kernel

/-- Both the directed rectangle price and the divisibility of the level replay. -/
theorem all_spatial_words {i : ℕ} (fit : i < 614) : entry_ok i := by
  by_cases h32 : i < 32
  · exact chunk_at (i:=i) checked000 (by omega) h32
  by_cases h64 : i < 64
  · exact chunk_at (i:=i) checked032 (by omega) h64
  by_cases h96 : i < 96
  · exact chunk_at (i:=i) checked064 (by omega) h96
  by_cases h128 : i < 128
  · exact chunk_at (i:=i) checked096 (by omega) h128
  by_cases h160 : i < 160
  · exact chunk_at (i:=i) checked128 (by omega) h160
  by_cases h192 : i < 192
  · exact chunk_at (i:=i) checked160 (by omega) h192
  by_cases h224 : i < 224
  · exact chunk_at (i:=i) checked192 (by omega) h224
  by_cases h256 : i < 256
  · exact chunk_at (i:=i) checked224 (by omega) h256
  by_cases h288 : i < 288
  · exact chunk_at (i:=i) checked256 (by omega) h288
  by_cases h320 : i < 320
  · exact chunk_at (i:=i) checked288 (by omega) h320
  by_cases h352 : i < 352
  · exact chunk_at (i:=i) checked320 (by omega) h352
  by_cases h384 : i < 384
  · exact chunk_at (i:=i) checked352 (by omega) h384
  by_cases h416 : i < 416
  · exact chunk_at (i:=i) checked384 (by omega) h416
  by_cases h448 : i < 448
  · exact chunk_at (i:=i) checked416 (by omega) h448
  by_cases h480 : i < 480
  · exact chunk_at (i:=i) checked448 (by omega) h480
  by_cases h512 : i < 512
  · exact chunk_at (i:=i) checked480 (by omega) h512
  by_cases h544 : i < 544
  · exact chunk_at (i:=i) checked512 (by omega) h544
  by_cases h576 : i < 576
  · exact chunk_at (i:=i) checked544 (by omega) h576
  by_cases h608 : i < 608
  · exact chunk_at (i:=i) checked576 (by omega) h608
  exact chunk_at (i:=i) checked608 (by omega) fit

#print axioms all_spatial_words

end OppermannP2.AdaptivePairSpatialData
