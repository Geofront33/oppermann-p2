import OppermannP2.Analytic.AdaptiveD9BandPairRoute

/-! Check all 128 grid residues once, then obtain each box word by integer
shifts and one directed division. -/

namespace OppermannP2.AdaptivePairSpatialWord

open LegendreP2 BrunBudget AdaptivePairD6Words

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

private def gridResidueTape : ℕ := 0xfe9e115c96bfd3e0c0d0f5fbdfed6d006fa83b2db8c4f92959bb779f7d0df73243f67a416c8c5f5257d153d4f3d28fde52df281773c721f13230a7c4cefe4b99bf44ee990f9824bed4f301ef05ec0718b6629eac0c6e7f34e97c3840822e8396a5051de6f85aab035e5b906e7916e47b6ca04bde33f8972d2de2055b00128e0ccdeec3e4df9612decc5de60f482712dd2d81851b0dbfbb797ed7dacb946f3d0d99d15c28aad870394c7f6d744fccae80d61b5dfeb0cd4f35aabe0dd3ccf099964d2a81d92019d184df62619d06333daff1cf4318cf28cce248c152efcd078b865f7cbec14ff016cad2265e514c9b9bd867cac8a2d85c9e3c78d74c8b9bc67990b5b7ec5672a11628c4563ecc607c346ccda319c238d2312b0c12c4cca730c0213aa1fd2bf1799b6869be0f680991fbd08a39f63cbc034a7efe6baff5ab21e8b9fcd245371b8fbaf476ddb7fbefca974b6fd91e3333b60093a8690b504f33403db40aaea26f1b311c412b2ab21a31a66f7b123f581dbdb02f0dcbbfdaf3b78ad71cae493452d2cad583eea4b0ac6896a4c67ab7a39b5b14aa8d2652f46a9a15ab4f22a8b6d51682aa7cd93b4f0aa6e594cff5fa5fed6a9b83a5195786c55a43515ae107a3520f68ee6a2704303128a18faeca8b5a0b0510fbf59fd2282569b9ef532609729e196e18a2a9d3ed9a73239c65736833d9b8d39b9da39ab62afc99b99e04593254990b87e26b29837f05191f97657d49f5996942d3724095c3fe86da994f4efa90299426ff0fae9935a2b2f173928e727d98591c3d373ae190fa4c8bf1c9031dc431728f6a8117e968ea4398b4848ddf04202538d1adf5b8088c57c9c46678b95c1e3ec78ad4c6452e38a14d5754b18955ee0363188980e8094487db357ff7e871f61969fb8664915b93485aac367cd384f1f656386843a28c3ad88383594ef0482cd8698ac98218af437448164d1f3bc380b1ed4fd9b80000000000

private def gridResidue (i : ℕ) : ℕ := (gridResidueTape >>> (44*i)) % 2^44

private theorem grid_residue_checked : ∀ i : Fin 128, gridResidue i.val=(Grid.cell i.val).2 :=
  by decide +kernel

def fastGridUpper (z : ℤ) : ℕ :=
  let k := z/128
  let h := gridResidue ((z%128).toNat)
  if 0≤k then h*2^k.toNat
  else if 44≤(-k).toNat then 1 else Elementary.up h (2^(-k).toNat)

theorem fastGridUpper_eq (z : ℤ) : fastGridUpper z=Grid.upper z := by
  let i := (z%128).toNat
  have fit : i<128 := by unfold i; omega
  have word := grid_residue_checked ⟨i,fit⟩
  unfold fastGridUpper Grid.upper
  change (if 0≤z/128 then gridResidue i*2^(z/128).toNat else
    if 44≤(-(z/128)).toNat then 1 else Elementary.up (gridResidue i) (2^(-(z/128)).toNat)) = _
  rw [word]

def fastPowers (p t a : ℕ) : Powers :=
  ⟨fastGridUpper (16*diagonalNumerator p t p a),fastGridUpper (4*positiveNumerator p t p a),
    fastGridUpper (4*negativeNumerator p t p a),unit⟩

theorem fastPowers_eq (p t a : ℕ) : fastPowers p t a=powers p t a := by
  simp only [fastPowers,powers,fastGridUpper_eq]

def fastRectangleAt (a : ℕ) (left : Bool) (p t rho tau : ℕ) : Option ℕ :=
  if 4*diagonalNumerator p t p a ≤ 128 ∧ positiveNumerator p t p a ≤ 128 ∧
    negativeNumerator p t p a ≤ 128 then
    let w := fastPowers p t a
    some (if left then productWord (upperRoot (productWord rho tau*unit)) (modes w rho 77 62 71)
      else scaleWord (BrunD6Budget.word w rho tau) 77 100)
  else none

theorem fastRectangleAt_eq (a : ℕ) (left : Bool) (p t rho tau : ℕ) :
    fastRectangleAt a left p t rho tau=rectangleAt a left p t rho tau := by
  simp only [fastRectangleAt,rectangleAt,fastPowers_eq,leftWord,rightWord]

#print axioms grid_residue_checked
#print axioms fastRectangleAt_eq

end OppermannP2.AdaptivePairSpatialWord
