import OppermannP2.Analytic.AdaptiveD9BandPriceMonotone

/-! Exact normalized exponent words from the 32 residues modulo 32. -/

namespace OppermannP2.BrunBudget

open private positive_exponent from OppermannP2.Analytic.AdaptiveD9ExactPower

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option exponentiation.threshold 10000000

private def residueRoot (r : Fin 32) : ℕ :=
  (#[340282366920938463463374607431768211456,
  347733580493780928808815525413232318463,
  355347954397881497469693820312941593445,
  363129061379268183054409103015746005702,
  371080552416919877990254144423618836769,
  379206158435844908567120201511007136140,
  387509692057671125757173759353116005297,
  395995049389568927485635351243707890857,
  404666211852346594250993303657235475949,
  413527248048575700063190621807885975103,
  422582315671623143209658160621680851875,
  431835663456485535184501868034162408784,
  441291633173341300231635313146233675831,
  450954661664755881561334596973168424167,
  460829282927495932806257588496781041033,
  470920130239929304298025333036889062173,
  481231938336009023090067544955250113855,
  491769545626861323362696571041887996740,
  502537896471020120178167541282683969269,
  513542043494373144987253420283291307883,
  524787149960908286534551047407666937455,
  536278492195372516811793838712337650429,
  548021462058980139650986827344895118811,
  560021569479331990861208429553526800465,
  572284445035732655173711722608636624829,
  584815842601118758604519823412645024969,
  597621642041837957368401646513237157781,
  610707851976545388646357812753892598234,
  624080612595512087056877092422975007222,
  637746198541668216624466244785101566502,
  651711021854732934677531515596332605319,
  665981634979812305033056349520727310234] : Array ℕ)[r.val]

private theorem residueRoot_checked : ∀ r : Fin 32,
    residueRoot r=exactPower32 (4096+(r.val:ℤ)-1376) := by decide +kernel

private theorem residueRoot_tight (r : Fin 32) :
    0<residueRoot r ∧ 2^(4096+r.val)≤(residueRoot r)^32 ∧ (residueRoot r-1)^32<2^(4096+r.val) := by
  let e : ℤ := 4096+r.val-1376
  have positive : 0≤e+1376 := by dsimp [e]; omega
  have index : (e+1376).toNat=4096+r.val := by dsimp [e]; omega
  have tight := exactPower32_tight e
  dsimp only at tight
  have known : exactPower32 e=residueRoot r := (residueRoot_checked r).symm
  rw [known] at tight
  have upper := (positive_exponent positive _).mp tight.2.1
  have below : (residueRoot r-1)^32<2^(e+1376).toNat :=
    Nat.lt_of_not_ge (fun bad => tight.2.2 ((positive_exponent positive _).mpr bad))
  rw [index] at upper below
  exact ⟨tight.1,upper,below⟩

private def residueRounded (n : ℕ) : ℕ :=
  ceilDiv (residueRoot ⟨n%32,Nat.mod_lt _ (by decide)⟩) (2^(128-n/32))

private theorem residueRounded_tight (n : ℕ) (small : n<4128) :
    0<residueRounded n ∧ 2^n≤(residueRounded n)^32 ∧ (residueRounded n-1)^32<2^n := by
  let r : Fin 32 := ⟨n%32,Nat.mod_lt _ (by decide)⟩
  let d : ℕ := 2^(128-n/32)
  let u := residueRoot r
  let w := residueRounded n
  have dp : 0<d := Nat.two_pow_pos _
  have cover : u≤d*w := (ceilDiv_le_iff_le_mul dp).mp (le_refl (ceilDiv u d))
  have up : 0<u := (residueRoot_tight r).1
  have wp : 0<w := by
    by_contra h
    have zero : w=0 := by omega
    rw [zero,mul_zero] at cover
    omega
  have previous : d*(w-1)≤u-1 := by
    suffices before : d*(w-1)<u by omega
    apply Nat.lt_of_not_ge
    intro opposite
    have impossible : w≤w-1 := (ceilDiv_le_iff_le_mul dp).mpr opposite
    omega
  have digits := Nat.div_add_mod n 32
  have target : 2^(4096+r.val)=d^32*2^n := by
    unfold d
    rw [←pow_mul,←pow_add]
    congr 1
    dsimp [r]
    omega
  obtain ⟨_,upper,below⟩ := residueRoot_tight r
  change 2^(4096+r.val)≤u^32 at upper
  change (u-1)^32<2^(4096+r.val) at below
  have upperScaled := upper.trans (pow_le_pow_left₀ (Nat.zero_le _) cover 32)
  have belowScaled := (pow_le_pow_left₀ (Nat.zero_le _) previous 32).trans_lt below
  rw [target,mul_pow] at upperScaled belowScaled
  refine ⟨wp,(Nat.mul_le_mul_left_iff (Nat.pow_pos dp)).mp upperScaled,?_⟩
  exact Nat.lt_of_not_ge (fun opposite => (Nat.not_le_of_gt belowScaled) (Nat.mul_le_mul_left _ opposite))

/-- Compute the same least word using a fixed size look-up before falling back. -/
def residuePower32 (e : ℤ) : ℕ :=
  if 0<e+1376 ∧ e+1376<4128 then residueRounded (e+1376).toNat else exactPower32 e

private theorem residuePower32_tight (e : ℤ) :
    0<residuePower32 e ∧ PowerWord e 32 (residuePower32 e) ∧ ¬PowerWord e 32 (residuePower32 e-1) := by
  by_cases live : 0<e+1376 ∧ e+1376<4128
  · rw [residuePower32,ite_eq_left live]
    obtain ⟨positive,upper,below⟩ := residueRounded_tight (e+1376).toNat (by omega)
    have normalized : 0≤e+1376 := by omega
    exact ⟨positive,(positive_exponent normalized _).mpr upper,
      fun bad => (Nat.not_le_of_gt below) ((positive_exponent normalized _).mp bad)⟩
  · simpa only [residuePower32,ite_eq_right live] using exactPower32_tight e

private theorem upperWord_mono {e : ℤ} {d a b : ℕ} (order : a≤b) (certified : PowerWord e d a) :
    PowerWord e d b := by
  have raised := pow_le_pow_left₀ (Nat.zero_le a) order d
  unfold PowerWord at *
  split_ifs at certified ⊢
  · exact certified.trans raised
  · exact certified.trans (Nat.mul_le_mul_right _ raised)

private theorem tightWord_unique {e : ℤ} {a b : ℕ} (a_upper : PowerWord e 32 a)
    (a_min : ¬PowerWord e 32 (a-1)) (b_upper : PowerWord e 32 b) (b_min : ¬PowerWord e 32 (b-1)) : a=b := by
  apply le_antisymm
  · by_contra order
    exact a_min (upperWord_mono (by omega : b≤a-1) b_upper)
  · by_contra order
    exact b_min (upperWord_mono (by omega : a≤b-1) a_upper)

theorem residuePower32_eq_exact (e : ℤ) : residuePower32 e=exactPower32 e := by
  have a := residuePower32_tight e
  have b := exactPower32_tight e
  exact tightWord_unique a.2.1 a.2.2 b.2.1 b.2.2

theorem residuePower32_eq_packed {tape bits count : ℕ} {lo : ℤ}
    (checked : ∀ i : Fin count, PackedPowerCondition tape bits lo i.val) (e : ℤ) :
    residuePower32 e=packedPowerWord tape bits count lo e := by
  have a := residuePower32_tight e
  exact tightWord_unique a.2.1 a.2.2 (packedPowerWord_sound checked e) (packedPowerWord_least checked e)

#print axioms residueRoot_checked
#print axioms residuePower32_eq_exact
#print axioms residuePower32_eq_packed

end OppermannP2.BrunBudget
