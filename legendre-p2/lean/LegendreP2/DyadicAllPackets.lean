module

public import LegendreP2.DyadicModelPackets
public import LegendreP2.DyadicMassRounding
public import LegendreP2.Dyadic

@[expose] public section

namespace LegendreP2.DyadicRosserSchedule
open Finset BlockSieve Rosser.Groups DyadicBlockMachine
noncomputable section

def outerBounds (k : ℕ) : ℕ×ℕ :=
  ((DyadicPrimeMass.massLower Q k (k+1)).toNat,(DyadicPrimeMass.massUpper Q k (k+1)).toNat)

def outerPacket (k : ℕ) :=
  implicitPacket (2^min 50 (k/4)) (outerBounds k).1 (outerBounds k).2

def widePacket (v : ℕ) := if v≤248 then packet v else outerPacket (v-1)

private theorem outer_sizes : ∀i:Fin 138,
    let k:=248+i.val
    let x:=2^min 50 (k/4)
    let b:=outerBounds k
    2≤x ∧ 0<b.1 ∧ b.2<Q ∧ hNum x b.2<Q := by decide +kernel

theorem outer_bounds (theta : DyadicPrimeMass.Theta4) {k : ℕ} (lo : 248≤k) :
    ((outerBounds k).1:ℝ)≤Q*(∑p∈blockPrimes (k+1),(p:ℝ)⁻¹) ∧
    (Q:ℝ)*(∑p∈blockPrimes (k+1),(p:ℝ)⁻¹)≤(outerBounds k).2 := by
  rw [block_eq_dyadic (by omega : 4<k)]
  have b:=DyadicPrimeMass.rounded_mass theta Q (Nat.lt_succ_self k) (by omega : k+1≤k+4) (by omega)
  have low : 0≤DyadicPrimeMass.massLower Q k (k+1):=le_max_left .. 
  change _ ≤ _ ∧ _ ≤ _
  simp only [outerBounds,←one_div]
  constructor
  · exact (by exact_mod_cast Int.toNat_of_nonneg low : (((DyadicPrimeMass.massLower Q k (k+1)).toNat:ℕ):ℝ) = (DyadicPrimeMass.massLower Q k (k+1):ℝ)).le.trans b.1
  · exact b.2.trans (by exact_mod_cast Int.self_le_toNat (DyadicPrimeMass.massUpper Q k (k+1)))

theorem outerPacket_sound (theta : DyadicPrimeMass.Theta4) {k : ℕ} (lo : 248≤k) (hi : k<386) :
    (outerPacket k).Sound (blockPrimes (k+1)) := by
  have size:=outer_sizes ⟨k-248,by omega⟩
  dsimp only at size;rw [show 248+(k-248)=k by omega] at size
  have b:=outer_bounds theta lo
  exact implicit_sound _ (fun _ hp=>(mem_block.mp hp).1) size.1 (fun _ hp=>DyadicPrimeMass.smallest_in_block hp)
    b.1 b.2 size.2.2.1 size.2.2.2

theorem widePacket_sound (bt : DusartReduction.ButheTheta2) (theta : DyadicPrimeMass.Theta4)
    {v : ℕ} (stop : v≤386) : (widePacket v).Sound (bucket v) := by
  unfold widePacket;split_ifs with small
  · exact packet_sound bt small
  · rw [bucket,if_neg (by omega)]
    exact (show v-1+1=v by omega) ▸ outerPacket_sound theta (k:=v-1) (by omega) (by omega)

/-- Every group through every actual cutoff in the 540-row certificate
has a common prime-coefficient and Euler-product enclosure. -/
theorem packets_for_row (bt : DusartReduction.ButheTheta2) (theta : DyadicPrimeMass.Theta4)
    {a b k v : ℕ} (row : (a,b,k)∈Certificate.dyadicRows) (live : v≤Dyadic.Z a) :
    (widePacket v).Sound (bucket v) := by
  have all : Certificate.dyadicRows.all (fun entry=>decide (Dyadic.Z entry.1≤386))=true := by decide +kernel
  exact widePacket_sound bt theta (live.trans (of_decide_eq_true (List.all_eq_true.mp all _ row)))

end
end LegendreP2.DyadicRosserSchedule
