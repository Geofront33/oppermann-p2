import NearMarkedTileGeometry988
import NearSmoothProfiles988
import NearLeadingPrimeBand1000

/-! Price actual marked energies using the same width-scaled profile
for the full quotient and for each peeled fibre. -/
namespace OppermannP2.NearMarkedTilePrices988

open Finset Real TentTailCount
open LegendreP2.FullScore (Cell)
open EulerScoreLaw (law)
open ScoreSievePhysicalAxes (ordinarySet)
open ScoreSievePhysicalPackets (mark)
open TailHeight (height2 height2_log)
open NearMarkedTilePhysical
open NearMarkedTileGeometry988
open NearScalarQuote988
open NearActualPeelMass1000 (leading leadingSet)
open ActualMarkedIdentityBox (guardedEnergy)
open SmoothProfileRecurrence (profile)
open scoped Classical

noncomputable section

def index (a t : ℚ) : ℕ := ⌊32*a/t⌋₊

def rate (c : ℚ) : ℝ := 2.004*(1-(263/125:ℝ)*(c:ℝ))^2/((c:ℝ)*(anchorLog:ℝ))

def charge (n : ℕ) (k : Cell) (A : Finset ℕ) : ℝ :=
  4*((2^k.1:ℕ):ℝ)*guardedEnergy n boundary A

theorem rate_nonneg {c : ℚ} (c0 : 0 ≤ c) : 0 ≤ rate c := by
  have cc : (0:ℝ) ≤ c := by exact_mod_cast c0
  have L0 : (0:ℝ) ≤ anchorLog := by norm_num [anchorLog]
  unfold rate
  positivity

theorem mesh {n : ℕ} {a t : ℚ} (height : 988 ≤ height2 n) (a0 : 0 ≤ a) (tlo : 0.044 ≤ t) :
    0.044*(988*0.6931471803:ℝ) ≤ log (exp ((t:ℝ)*logReference n)) ∧
    (index a t:ℝ)/32*log (exp ((t:ℝ)*logReference n)) ≤ (a:ℝ)*logReference n := by
  let L := logReference n
  have L0 : 0 ≤ L := zero_le_one.trans (log_one height)
  have tlo' : (0.044:ℝ) ≤ t := by
    have h := (Rat.cast_le (K:=ℝ)).2 tlo
    norm_num at h ⊢
    exact h
  have tp := (by norm_num : (0:ℝ)<0.044).trans_le tlo'
  have h0 := anchor_floor height
  norm_num [anchorLog] at h0
  have jf : (index a t:ℚ) ≤ 32*a/t := Nat.floor_le (by positivity)
  have jf' : (index a t:ℝ) ≤ 32*(a:ℝ)/(t:ℝ) := by exact_mod_cast jf
  have jm : (index a t:ℝ)/32*(t:ℝ) ≤ a := by
    have h := (le_div_iff₀ tp).mp jf'
    linarith only [h]
  rw [log_exp]
  constructor
  · have bound := (mul_le_mul_of_nonneg_left h0 (by norm_num : (0:ℝ) ≤ 0.044)).trans
      (mul_le_mul_of_nonneg_right tlo' L0)
    linarith only [bound]
  · rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right jm L0

private theorem harmonic_read (s : ℕ) (a t : ℚ) :
    (harmonicMass s a t:ℝ) =
      profile NearSmoothProfiles988.harmonic43 (index a t)*(0.433*(quotientStep s:ℝ)*(anchorLog:ℝ)) := by
  have p : profile NearSmoothProfiles988.harmonic43 (index a t) =
      (NearProfileWords988.harmonicWords[min (index a t) SmoothProfileRecurrence.last]! : ℝ)/
        SmoothProfileRecurrence.scale := NearProfileWords988.harmonic_word _
  rw [p]
  unfold harmonicMass index
  push_cast
  norm_num

private theorem quotient_width (n s j : ℕ) :
    (quotientEnd s (j+1):ℝ)*logReference n-(quotientEnd s j:ℝ)*logReference n =
      (quotientStep s:ℝ)*logReference n := by rw [←sub_mul,edge_width]

private theorem pay {n : ℕ} {k : Cell} {terminal : ℕ → ℤ} {A : Finset ℕ}
    {s : ℕ} {a t c : ℚ} {D : ℝ}
    (height : 988 ≤ height2 n) (large : 3 ≤ cutoff n)
    (actual : A ⊆ columns n boundary terminal k)
    (ce : 77 ≤ (c:ℝ)*logReference n)
    (tagLow : ∀ m∈A, (c:ℝ)*logReference n ≤ log (mark n m:ℝ))
    (mass : (∑ u∈NearActualPeelMass1000.quotientSet n A,1/(u:ℝ)) ≤
      D*((0.433*((quotientStep s:ℝ)*logReference n))*profile NearSmoothProfiles988.harmonic43 (index a t))) :
    charge n k A ≤ rate c*(D*(harmonicMass s a t:ℝ)) := by
  let L := logReference n
  have lp : 0 < L := zero_lt_one.trans_le (log_one height)
  have cp : 0 < (c:ℝ) := pos_of_mul_pos_left ((by norm_num : (0:ℝ)<77).trans_le ce) lp.le
  have anchor0 : 0 < (anchorLog:ℝ) := by norm_num [anchorLog]
  have raw := NearActualEnergy1000.marked_energy lp large ce
    (fun _ hm => witnessed (actual hm)) (fun _ hm => tagged (actual hm)) tagLow mass
  refine raw.trans_eq ?_
  change 2.004*(1-(263/125:ℝ)*((c:ℝ)*L)/L)^2/((c:ℝ)*L) *
    (D*((0.433*((quotientStep s:ℝ)*L))*profile NearSmoothProfiles988.harmonic43 (index a t))) = _
  rw [harmonic_read, rate]
  field_simp [lp.ne',cp.ne',anchor0.ne']

theorem bin_price {n s j : ℕ} {terminal : ℕ → ℤ} {k : Cell} {A : Finset ℕ} {c t : ℚ}
    (height : 988 ≤ height2 n) (large : 3 ≤ cutoff n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (hs : s < 6) (actual : A ⊆ columns n boundary terminal k)
    (ce : 77 ≤ (c:ℝ)*logReference n)
    (tagLow : ∀ m∈A,(c:ℝ)*logReference n ≤ log (mark n m:ℝ))
    (tlo : 0.044 ≤ t)
    (support : ∀ m∈A,∀ p∈(m/mark n m).primeFactors,log (p:ℝ) ≤ (t:ℝ)*logReference n)
    (span : ∀ m∈A,(quotientEnd s j:ℝ) ≤ quotientPosition n m ∧
      quotientPosition n m ≤ (quotientEnd s (j+1):ℝ)) :
    charge n k A ≤ rate c*(harmonicMass s (quotientEnd s j) t:ℝ) := by
  let L := logReference n
  let a := quotientEnd s j
  let T := exp ((t:ℝ)*L)
  have lp : 0 < L := zero_lt_one.trans_le (log_one height)
  obtain ⟨left,step⟩ := edge_fin hs
  have a0 : 0 ≤ a := by
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [Rat.cast_zero,edge_cast]
    positivity
  obtain ⟨floor,idx⟩ := mesh height a0 tlo
  have logSpan (m : ℕ) (hm : m∈A) :
      (a:ℝ)*L ≤ log ((m/mark n m:ℕ):ℝ) ∧
      log ((m/mark n m:ℕ):ℝ) ≤ (quotientEnd s (j+1):ℝ)*L :=
    ⟨(le_div_iff₀ lp).mp (span m hm).1,(div_le_iff₀ lp).mp (span m hm).2⟩
  have primes (m : ℕ) (hm : m∈A) (p : ℕ) (hp : p∈(m/mark n m).primeFactors) :
      (p:ℝ) ≤ T := (log_le_iff_le_exp (Nat.cast_pos.mpr
        (Nat.prime_of_mem_primeFactors hp).pos)).mp (support m hm p hp)
  have ord : (a:ℝ)*L ≤ (quotientEnd s (j+1):ℝ)*L := by
    apply mul_le_mul_of_nonneg_right _ lp.le
    linarith only [edge_width s j,step]
  have mass := NearMarkedBandEnergy1000.marked_smooth_mass_of_bound (log_one height)
    (by norm_num [boundary]) large choices (fun _ hm => witnessed (actual hm)) primes logSpan
    (B:=(0.433*((quotientStep s:ℝ)*L))*profile NearSmoothProfiles988.harmonic43 (index a t)) (by
      intro P prime supports
      exact NearSmoothProfiles988.harmonic_bound (index a t) (exp_pos _) floor prime
        (width_floor height hs) (exp_pos _) (exp_le_exp.mpr ord)
        (by rw [log_exp,log_exp]; exact (quotient_width n s j).le)
        (by simpa only [log_exp] using idx) supports)
  have final := pay height large actual ce tagLow (D:=1) (a:=a) (t:=t) (s:=s)
    (by simpa only [one_mul] using mass)
  simpa only [one_mul,a] using final

private theorem prime_mass {n : ℕ} (height : 988 ≤ height2 n) {low high : ℚ}
    (low43 : (0.043:ℚ) ≤ low) (bandOrd : low ≤ high) (P : Finset ℕ)
    (support : ∀ p∈P,p.Prime ∧ (low:ℝ)*logReference n ≤ log (p:ℝ) ∧
      log (p:ℝ) ≤ (high:ℝ)*logReference n) :
    (∑ p∈P,1/(p:ℝ)) ≤ (primeMass low high:ℝ) := by
  have low43' : (0.043:ℝ) ≤ low := by
    have cast := (Rat.cast_le (K:=ℝ)).2 low43
    norm_num at cast ⊢
    exact cast
  have dp := (by norm_num : (0:ℝ)<0.043).trans_le low43'
  have anchor0 : 0 < (anchorLog:ℝ) := by norm_num [anchorLog]
  have threshold : 4 ≤ (low:ℝ)*(anchorLog:ℝ) := by
    have h := mul_le_mul_of_nonneg_right low43' anchor0.le
    norm_num [anchorLog] at h ⊢
    linarith only [h]
  have l2 := log_nonneg (by norm_num : (1:ℝ)≤2)
  have HL := mul_le_mul_of_nonneg_right height l2
  rw [height2_log] at HL
  have cut : (42:ℝ)*log 2 ≤ (low:ℝ)*logReference n := by
    have A := mul_le_mul_of_nonneg_left HL dp.le
    have B := mul_le_mul_of_nonneg_right low43' (by positivity : 0 ≤ (988:ℝ)*log 2)
    linarith only [A,B,l2]
  have fee := NearLeadingPrimeBand1000.reciprocal_band_from_floor (edge:=42) P anchor0 (anchor_floor height)
    dp ((Rat.cast_le (K:=ℝ)).2 bandOrd) threshold (by simpa only [Nat.cast_ofNat] using cut) support
  unfold primeMass
  push_cast
  exact fee

theorem peeled_price {n s j : ℕ} {terminal : ℕ → ℤ} {k : Cell} {A : Finset ℕ}
    {c low high t : ℚ}
    (height : 988 ≤ height2 n) (large : 3 ≤ cutoff n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (hs : s < 6) (actual : A ⊆ columns n boundary terminal k)
    (ce : 77 ≤ (c:ℝ)*logReference n)
    (tagLow : ∀ m∈A,(c:ℝ)*logReference n ≤ log (mark n m:ℝ))
    (low43 : (0.043:ℚ) ≤ low) (bandOrd : low ≤ high)
    (band : ∀ m∈A,(low:ℝ) ≤ leadingPosition n m ∧ leadingPosition n m ≤ (high:ℝ))
    (tlo : (0.044:ℚ) ≤ t) (cap : min high ((0.55-c-2*low)/3) ≤ t)
    (span : ∀ m∈A,(quotientEnd s j:ℝ) ≤ quotientPosition n m ∧
      quotientPosition n m ≤ (quotientEnd s (j+1):ℝ)) :
    charge n k A ≤ rate c*((primeMass low high:ℝ)*
      (harmonicMass s (max 0 (quotientEnd s j-high)) t:ℝ)) := by
  let L := logReference n
  let a := quotientEnd s j
  let T := exp ((t:ℝ)*L)
  let A₀ := max 0 (a-high)
  have lp : 0 < L := zero_lt_one.trans_le (log_one height)
  obtain ⟨floor,idx⟩ := mesh height (le_max_left 0 (a-high)) tlo
  have logSpan (m : ℕ) (hm : m∈A) :
      (a:ℝ)*L ≤ log ((m/mark n m:ℕ):ℝ) ∧
      log ((m/mark n m:ℕ):ℝ) ≤ (quotientEnd s (j+1):ℝ)*L :=
    ⟨(le_div_iff₀ lp).mp (span m hm).1,(div_le_iff₀ lp).mp (span m hm).2⟩
  have logBand (m : ℕ) (hm : m∈A) :
      (low:ℝ)*L ≤ log (leading (m/mark n m):ℝ) ∧
      log (leading (m/mark n m):ℝ) ≤ (high:ℝ)*L :=
    ⟨(le_div_iff₀ lp).mp (band m hm).1,(div_le_iff₀ lp).mp (band m hm).2⟩
  have cap' : min ((high:ℝ)*L) (((0.55-(c:ℝ)-2*(low:ℝ))/3)*L) ≤ log T := by
    have q : min (high:ℝ) ((0.55-(c:ℝ)-2*(low:ℝ))/3) ≤ (t:ℝ) := by
      have read := (Rat.cast_le (K:=ℝ)).2 cap
      push_cast at read
      norm_num at read ⊢
      exact read
    rw [log_exp,←min_mul_of_nonneg _ _ lp.le]
    exact mul_le_mul_of_nonneg_right q lp.le
  have idx' : (index A₀ t:ℝ)/32*log T ≤ max 0 ((a:ℝ)*L-(high:ℝ)*L) := by
    have eq : (A₀:ℝ)*L = max 0 ((a:ℝ)*L-(high:ℝ)*L) := by
      unfold A₀
      push_cast
      rw [max_mul_of_nonneg _ _ lp.le,zero_mul,sub_mul]
    exact idx.trans_eq eq
  let B := (0.433*((quotientStep s:ℝ)*L))*profile NearSmoothProfiles988.harmonic43 (index A₀ t)
  have B0 : 0 ≤ B :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (edge_fin hs).2.le lp.le))
      (SmoothProfileRecurrence.profile_nonneg _ _)
  have raw := NearActualPeelMass1000.peeled_mass_of_bound (log_one height)
    (by norm_num [boundary]) large choices (fun _ hm => witnessed (actual hm))
    (fun _ hm => tagged (actual hm)) (exp_pos _) tagLow
    (le_refl ((low:ℝ)*L)) logBand logSpan cap' idx'
    (B:=B) (by
      intro P C x y primes pos order wide lower supports
      apply NearSmoothProfiles988.harmonic_bound (index A₀ t) (exp_pos _) floor primes
        (width_floor height hs) pos order _ lower supports
      exact wide.trans_eq (quotient_width n s j))
  have bandPrime := NearActualPeelMass1000.leading_prime_band large
    (fun _ hm => witnessed (actual hm)) logBand
  have mass := raw.trans (mul_le_mul_of_nonneg_right
    (prime_mass height low43 bandOrd (leadingSet n A) bandPrime) B0)
  exact pay height large actual ce tagLow (a:=A₀) (t:=t) (s:=s) mass

#print axioms bin_price
#print axioms peeled_price

end
end OppermannP2.NearMarkedTilePrices988
