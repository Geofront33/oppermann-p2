import OppermannP2.Analytic.AdaptivePairSupportReadout

namespace OppermannP2.AdaptivePairSupportReadout

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

private theorem chunk_at {start count i k : ℕ}
    (check : ∀ t : Fin count, ∀ j : Fin 15, checked (start+t.val) (j.val+1))
    (lo : start ≤ i) (hi : i < start+count) (klo : 1 ≤ k) (khi : k ≤ 15) :
    checked i k := by
  simpa only [Nat.add_sub_of_le lo, Nat.sub_add_cancel klo] using
    check ⟨i-start,by omega⟩ ⟨k-1,by omega⟩

private theorem chk000 : ∀ t : Fin 16, ∀ j : Fin 15, checked (0+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk016 : ∀ t : Fin 16, ∀ j : Fin 15, checked (16+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk032 : ∀ t : Fin 16, ∀ j : Fin 15, checked (32+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk048 : ∀ t : Fin 16, ∀ j : Fin 15, checked (48+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk064 : ∀ t : Fin 16, ∀ j : Fin 15, checked (64+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk080 : ∀ t : Fin 16, ∀ j : Fin 15, checked (80+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk096 : ∀ t : Fin 16, ∀ j : Fin 15, checked (96+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk112 : ∀ t : Fin 16, ∀ j : Fin 15, checked (112+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk128 : ∀ t : Fin 16, ∀ j : Fin 15, checked (128+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk144 : ∀ t : Fin 16, ∀ j : Fin 15, checked (144+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk160 : ∀ t : Fin 16, ∀ j : Fin 15, checked (160+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk176 : ∀ t : Fin 16, ∀ j : Fin 15, checked (176+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk192 : ∀ t : Fin 16, ∀ j : Fin 15, checked (192+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk208 : ∀ t : Fin 16, ∀ j : Fin 15, checked (208+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk224 : ∀ t : Fin 16, ∀ j : Fin 15, checked (224+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk240 : ∀ t : Fin 16, ∀ j : Fin 15, checked (240+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk256 : ∀ t : Fin 16, ∀ j : Fin 15, checked (256+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk272 : ∀ t : Fin 16, ∀ j : Fin 15, checked (272+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk288 : ∀ t : Fin 16, ∀ j : Fin 15, checked (288+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk304 : ∀ t : Fin 16, ∀ j : Fin 15, checked (304+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk320 : ∀ t : Fin 16, ∀ j : Fin 15, checked (320+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk336 : ∀ t : Fin 16, ∀ j : Fin 15, checked (336+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk352 : ∀ t : Fin 16, ∀ j : Fin 15, checked (352+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk368 : ∀ t : Fin 16, ∀ j : Fin 15, checked (368+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk384 : ∀ t : Fin 16, ∀ j : Fin 15, checked (384+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk400 : ∀ t : Fin 16, ∀ j : Fin 15, checked (400+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk416 : ∀ t : Fin 16, ∀ j : Fin 15, checked (416+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk432 : ∀ t : Fin 16, ∀ j : Fin 15, checked (432+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk448 : ∀ t : Fin 16, ∀ j : Fin 15, checked (448+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk464 : ∀ t : Fin 16, ∀ j : Fin 15, checked (464+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk480 : ∀ t : Fin 16, ∀ j : Fin 15, checked (480+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk496 : ∀ t : Fin 16, ∀ j : Fin 15, checked (496+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk512 : ∀ t : Fin 16, ∀ j : Fin 15, checked (512+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk528 : ∀ t : Fin 16, ∀ j : Fin 15, checked (528+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk544 : ∀ t : Fin 16, ∀ j : Fin 15, checked (544+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk560 : ∀ t : Fin 16, ∀ j : Fin 15, checked (560+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk576 : ∀ t : Fin 16, ∀ j : Fin 15, checked (576+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk592 : ∀ t : Fin 16, ∀ j : Fin 15, checked (592+t.val) (j.val+1) :=
  by decide +kernel
private theorem chk608 : ∀ t : Fin 6, ∀ j : Fin 15, checked (608+t.val) (j.val+1) :=
  by decide +kernel

/-- Every chosen weight and support word is supplied by the verified packed replay. -/
theorem all_support_words {i k : ℕ} (fit : i < 614) (klo : 1 ≤ k) (khi : k ≤ 15) : checked i k := by
  by_cases h16 : i < 16
  · exact chunk_at (i:=i) chk000 (by omega) h16 klo khi
  by_cases h32 : i < 32
  · exact chunk_at (i:=i) chk016 (by omega) h32 klo khi
  by_cases h48 : i < 48
  · exact chunk_at (i:=i) chk032 (by omega) h48 klo khi
  by_cases h64 : i < 64
  · exact chunk_at (i:=i) chk048 (by omega) h64 klo khi
  by_cases h80 : i < 80
  · exact chunk_at (i:=i) chk064 (by omega) h80 klo khi
  by_cases h96 : i < 96
  · exact chunk_at (i:=i) chk080 (by omega) h96 klo khi
  by_cases h112 : i < 112
  · exact chunk_at (i:=i) chk096 (by omega) h112 klo khi
  by_cases h128 : i < 128
  · exact chunk_at (i:=i) chk112 (by omega) h128 klo khi
  by_cases h144 : i < 144
  · exact chunk_at (i:=i) chk128 (by omega) h144 klo khi
  by_cases h160 : i < 160
  · exact chunk_at (i:=i) chk144 (by omega) h160 klo khi
  by_cases h176 : i < 176
  · exact chunk_at (i:=i) chk160 (by omega) h176 klo khi
  by_cases h192 : i < 192
  · exact chunk_at (i:=i) chk176 (by omega) h192 klo khi
  by_cases h208 : i < 208
  · exact chunk_at (i:=i) chk192 (by omega) h208 klo khi
  by_cases h224 : i < 224
  · exact chunk_at (i:=i) chk208 (by omega) h224 klo khi
  by_cases h240 : i < 240
  · exact chunk_at (i:=i) chk224 (by omega) h240 klo khi
  by_cases h256 : i < 256
  · exact chunk_at (i:=i) chk240 (by omega) h256 klo khi
  by_cases h272 : i < 272
  · exact chunk_at (i:=i) chk256 (by omega) h272 klo khi
  by_cases h288 : i < 288
  · exact chunk_at (i:=i) chk272 (by omega) h288 klo khi
  by_cases h304 : i < 304
  · exact chunk_at (i:=i) chk288 (by omega) h304 klo khi
  by_cases h320 : i < 320
  · exact chunk_at (i:=i) chk304 (by omega) h320 klo khi
  by_cases h336 : i < 336
  · exact chunk_at (i:=i) chk320 (by omega) h336 klo khi
  by_cases h352 : i < 352
  · exact chunk_at (i:=i) chk336 (by omega) h352 klo khi
  by_cases h368 : i < 368
  · exact chunk_at (i:=i) chk352 (by omega) h368 klo khi
  by_cases h384 : i < 384
  · exact chunk_at (i:=i) chk368 (by omega) h384 klo khi
  by_cases h400 : i < 400
  · exact chunk_at (i:=i) chk384 (by omega) h400 klo khi
  by_cases h416 : i < 416
  · exact chunk_at (i:=i) chk400 (by omega) h416 klo khi
  by_cases h432 : i < 432
  · exact chunk_at (i:=i) chk416 (by omega) h432 klo khi
  by_cases h448 : i < 448
  · exact chunk_at (i:=i) chk432 (by omega) h448 klo khi
  by_cases h464 : i < 464
  · exact chunk_at (i:=i) chk448 (by omega) h464 klo khi
  by_cases h480 : i < 480
  · exact chunk_at (i:=i) chk464 (by omega) h480 klo khi
  by_cases h496 : i < 496
  · exact chunk_at (i:=i) chk480 (by omega) h496 klo khi
  by_cases h512 : i < 512
  · exact chunk_at (i:=i) chk496 (by omega) h512 klo khi
  by_cases h528 : i < 528
  · exact chunk_at (i:=i) chk512 (by omega) h528 klo khi
  by_cases h544 : i < 544
  · exact chunk_at (i:=i) chk528 (by omega) h544 klo khi
  by_cases h560 : i < 560
  · exact chunk_at (i:=i) chk544 (by omega) h560 klo khi
  by_cases h576 : i < 576
  · exact chunk_at (i:=i) chk560 (by omega) h576 klo khi
  by_cases h592 : i < 592
  · exact chunk_at (i:=i) chk576 (by omega) h592 klo khi
  by_cases h608 : i < 608
  · exact chunk_at (i:=i) chk592 (by omega) h608 klo khi
  exact chunk_at (i:=i) chk608 (by omega) fit klo khi

#print axioms all_support_words

end OppermannP2.AdaptivePairSupportReadout
