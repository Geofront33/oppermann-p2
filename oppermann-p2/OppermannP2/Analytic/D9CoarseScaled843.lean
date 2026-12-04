import OppermannP2.Analytic.D9CoarseVerified843
import OppermannP2.Analytic.D9RunReceiptsHeight
import OppermannP2.Analytic.D9TerminalPairsSmallBank829

/-! Retime the checked 843 run ledger and reuse the same aligned pair bank. -/

namespace OppermannP2.D9Terminal.H843

open Finset FineD9 SievePointwise
open BrunBudget D9CoarseProfile
open HalfTable (scale halfTableVolume)
open HalfTable.Packed (expandQuarter)
open HalfTable.Packed.HighReadout
open HalfTable.Packed.TerminalCutoff341 (table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open LegendreP2.DyadicPrimeMass (boundary)
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

theorem verified_height_of_books {n h B T S F : ℕ} (first : 843≤h) (last : h<851)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (rough_bound : B ≤ scale-expandQuarter physical false (offset h))
    (top_bound : (∑ i∈Ico 393 414,markedBitWords (expandQuarter physical) (offset h) 341 1655 i) ≤ T)
    (space : ℕ→ℕ) (space_total : (∑ i∈Ico 85 393,space i) ≤ S)
    (space_sound : ∀ A i, 1999≤n → (A=n^2 ∨ A=n*(n+1)) → i∈Ico 85 393 →
      (2:ℕ)^(4*h) ≤ (n^2+2*n)^4 →
      |halfTentRectangle n A (upperModuli 341 (level i)) (primesInBit anchor i) sieveSign (weight 1655)| ≤
        value (space i)*halfTableVolume n 341)
    (credit : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*1655*halfTableVolume n 341 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 341),halfTent n A m*refund (4*(h+1):ℕ) 1655 m)
    (margin : (0:ℤ) < ((B*initialWord (4*(h+1)) 1655/scale:ℕ):ℤ) -
      ((8311172041328+S+T:ℕ):ℤ) - dyadicSquareDebit (4*h) 341 scale+F) :
    HoldsAt n := by
  have large : (2:ℕ)^48≤ n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n h).mp lo))
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hn : 1999≤ n := (by decide : 1999≤ 2^48).trans large
  have raw : 2^(4*h)≤((n+1)^2-1)^4 := (quarter_score_le_iff _ h).mpr lo
  have lower : 2^(4*h)≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤ 2^(4*(h+1)) := by
    rw [←window_x,Nat.mul_comm 4 (h+1),pow_mul]
    exact Nat.pow_le_pow_left hi.le 4
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=4*h)
    (J:=4*(h+1)) (z:=341) (Y:=1655) («width»:=28913) (offset:=offset h) (split:=393)
    (F:=F) (B:=B) (H:=8311172041328) (S:=S) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold offset; omega) (by decide) (by decide) harmonic space
    (fun A _ => table_sound (a:=4*h) large (by omega) raw) ?_ ?_
    rough_bound harmonic_exact.le space_total top_bound margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (341/4) ((1655-1)/4) := by
      obtain ⟨l,r⟩ := mem_Ico.mp inside
      exact mem_Icc.mpr ⟨l,by omega⟩
    exact D9Terminal.one_mark theta (by decide) (by decide) (by decide) inAll (level_fit i)
      snapshot_checked (space_sound A i hn side inside lower)
  · intro A hA
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have npos : 0<n := by omega
    have left : 1≤ A := by
      rcases side with rfl|rfl
      · exact show 0<n^2 by positivity
      · exact show 0<n*(n+1) by positivity
    exact credit A large left raw

noncomputable def runSpatialAt (H i : ℕ) : ℕ := productWord (heightWord (H-843)) (runSpatial i)

theorem runSpatialAt_sound {n A i H : ℕ} (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 843≤H)
    (score : (2:ℕ)^(4*H)≤(n^2+2*n)^4) (hi : i∈Ico 85 393) :
    |halfTentRectangle n A (upperModuli 341 (level i)) (primesInBit anchor i) sieveSign (weight 1655)| ≤
      value (runSpatialAt H i)*halfTableVolume n 341 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_height Registry843.checked Registry843.lookup physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide) live (by omega : level i≤4*((level i+3)/4))
    physicalProfile (fun _ low high => physical_support theta low high (profile_level_fit i))

theorem runSpatialAt_total (H : ℕ) :
    (∑ i∈Ico 85 393,runSpatialAt H i)≤productWord (heightWord (H-843)) 53745267861+308 :=
  sum_height_words_le (Ico 85 393) runSpatial runSpatial_total.le

private def lowerTail : ℕ := packedLowerTail% physical,5520
private def upperTail : ℕ := packedUpperTail% physical,7093
private def roughAt (h : ℕ) : ℕ := roughRead lowerTail 5520 h
private def markAt (h : ℕ) : ℕ := topRead upperTail 7093 h 1655 393

private theorem rough_bound {first h : ℕ} (higher : first≤h) (past : h<851) :
    roughAt first ≤ scale-expandQuarter physical false (offset h) := by
  have at_first := rough_eq (words:=physical) (tail:=lowerTail) (start:=5520) (h:=first)
    (by rfl) (by unfold offset; omega)
  apply at_first.ge.trans
  exact Nat.sub_le_sub_left (ordered_table false _ _ (offset_antitone higher) (by unfold offset; omega)) _

private theorem mark_bound {first h : ℕ} (known : 843 ≤ first) (higher : first ≤ h) (past : h < 851) :
    (∑ i∈Ico 393 414,markedBitWords (expandQuarter physical) (offset h) 341 1655 i) ≤ markAt first := by
  have concrete := top_le (words:=physical) (tail:=upperTail) (start:=7093) (h:=h) (z:=341) (Y:=1655) (split:=393)
    (by rfl) (by unfold offset; omega) (by decide)
  exact concrete.trans (topRead_le_at_left (words:=physical) (tail:=upperTail) (start:=7093)
    (first:=first) (h:=h) (Y:=1655) (split:=393) ordered_table (by rfl) higher
    (by unfold offset; omega) (by unfold offset; omega))

private theorem charge850 :
    154412349978 ≤ ∑ i∈range 11,H829.shortPairRow 341 850 3404 1655 128 i := by
  decide +kernel

private theorem refund850 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (square : (2:ℕ)^3400≤((n+1)^2-1)^4) (enough : 3404≤J) :
    (154412349978:ℝ)*1655*halfTableVolume n 341 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 341),halfTent n A m*refund (J:ℝ) 1655 m := by
  apply H829.shortPair_refund_read (h:=850) (J₀:=3404) (rows:=11) (cols:=128) hn hA
    (by decide) (by decide) (by decide) enough (by decide) square (by decide) (by decide) ?_ charge850
  intro i _ j _ _
  unfold offset QuarterRectangle.address gridBox endScore
  dsimp only
  omega

theorem scaled847_endpoint :
    (((roughAt 847*initialWord (4*849) 1655/scale:ℕ):ℤ) -
      ((8311172041328+19001821989+markAt 847:ℕ):ℤ)-((1:ℕ):ℤ)+((136902780790:ℕ):ℤ)) =
       9755570638 := by decide +kernel

theorem scaled849_endpoint :
    (((roughAt 849*initialWord (4*850) 1655/scale:ℕ):ℤ) -
      ((8311172041328+11298551079+markAt 849:ℕ):ℤ)-((1:ℕ):ℤ)+((136902780790:ℕ):ℤ)) =
       962754430 := by decide +kernel

theorem scaled850_endpoint :
    (((roughAt 850*initialWord (4*851) 1655/scale:ℕ):ℤ) -
      ((8311172041328+8712373963+markAt 850:ℕ):ℤ)-((1:ℕ):ℤ)+((154412349978:ℕ):ℤ)) =
       2071939349 := by decide +kernel

private theorem verified_scaled_cell {n h first past S F : ℕ} (anchorUsed : 843≤first)
    (loHeight : first≤h) (to_ : h<past) (pastValid : past≤851)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (paid : productWord (heightWord (first-843)) 53745267861+308 ≤ S)
    (pairs : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*1655*halfTableVolume n 341 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 341),halfTent n A m*refund (4*(h+1):ℕ) 1655 m)
    (positive : (0:ℤ)<((roughAt first*initialWord (4*past) 1655/scale:ℕ):ℤ) -
      ((8311172041328+S+markAt first:ℕ):ℤ)-((1:ℕ):ℤ)+(F:ℤ)) : HoldsAt n := by
  have square := square_debit_le_at_left (show 4*843≤4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit (4*843) 341 scale≤1)
  refine verified_height_of_books (anchorUsed.trans loHeight) (to_.trans_le pastValid) lo hi
    (rough_bound loHeight (to_.trans_le pastValid)) (mark_bound anchorUsed loHeight (to_.trans_le pastValid))
    (runSpatialAt first) ((runSpatialAt_total first).trans paid) ?_ pairs
    (integer_margin_of_right to_ le_rfl le_rfl square positive)
  intro A i hn side inside lower
  exact runSpatialAt_sound hn side anchorUsed
    ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 4 loHeight)).trans lower) inside

theorem verified_after847_height {n h : ℕ} (first : 847≤h) (past : h<851)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n := by
  by_cases early : h<849
  · refine verified_scaled_cell (first:=847) (past:=849) (S:=19001821989) (F:=136902780790)
      (by decide) first early (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled847_endpoint]; decide)
    intro A large left raw
    have raw843 := (Nat.pow_le_pow_right (by decide) (show 3372≤4*h by omega)).trans raw
    exact refund_read large left raw843 (by omega)
  by_cases before850 : h<850
  · have exact849 : h=849 := by omega
    subst h
    refine verified_scaled_cell (first:=849) (past:=850) (S:=11298551079) (F:=136902780790)
      (by decide) le_rfl (by decide) (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled849_endpoint]; decide)
    intro A large left raw
    exact refund_read large left ((Nat.pow_le_pow_right (by decide) (by decide : 3372≤4*849)).trans raw)
      (by decide)
  · have exact850 : h=850 := by omega
    subst h
    refine verified_scaled_cell (first:=850) (past:=851) (S:=8712373963) (F:=154412349978)
      (by decide) le_rfl (by decide) le_rfl lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled850_endpoint]; decide)
    intro A large left raw
    exact refund850 large left raw (by decide)

theorem verified_through851 {n : ℕ} (lo : 2^843≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^851) : HoldsAt n := by
  by_cases earlier : (n+1)^2-1<2^847
  · exact verified lo earlier
  exact of_binary_height_cells (fun _ => verified_after847_height) (le_of_not_gt earlier) hi

#print axioms runSpatialAt_sound
#print axioms scaled847_endpoint
#print axioms scaled849_endpoint
#print axioms scaled850_endpoint
#print axioms verified_through851

end OppermannP2.D9Terminal.H843
