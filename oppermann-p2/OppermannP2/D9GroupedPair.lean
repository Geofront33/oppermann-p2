import OppermannP2.D9PairBoxes

/-! Physical pair credits for the terminal table's multi-quarter cells. -/

namespace OppermannP2.FineD9

open Finset LegendreP2 SievePointwise
open HalfTable (Table Bounds scale halfTableVolume quarterPrefix)
open DyadicPrimeMass (Theta4 boundary)
open private mass_lower from OppermannP2.FineD9Pairs
open private sum_over_quarters from OppermannP2.FineD9

def groupedMassWord (a b : ℕ) : ℕ := ∑ v ∈ Ico a b, quarterMassLowerWord v

theorem groupedMassWord_sound (theta : Theta4) {a b : ℕ} (lo : 160 ≤ a) (order : a ≤ b) :
    (groupedMassWord a b:ℝ)/scale ≤ ∑ p ∈ FinePrimeMass.block (4*a) (4*b), (p:ℝ)⁻¹ := by
  rw [sum_over_quarters a b order,groupedMassWord,Nat.cast_sum,sum_div]
  apply sum_le_sum
  intro v hv
  have minimum : 160 ≤ v := lo.trans (mem_Ico.mp hv).1
  have word : rangeMassLowerWord 4 (4*v) = quarterMassLowerWord v := by
    unfold rangeMassLowerWord quarterMassLowerWord
    rw [show 4*v+4=4*(v+1) by omega,FinePrimeMass.massLower_quarter _ (by omega)]
  have recognized := mass_lower theta (d:=4) (a:=4*v) (by decide) (by decide) (by omega)
  rw [word,show 4*v+4=4*(v+1) by omega] at recognized
  exact recognized

structure QuarterRectangle where
  leftStart : ℕ
  leftEnd : ℕ
  rightStart : ℕ
  rightEnd : ℕ
  deriving DecidableEq, Repr

namespace QuarterRectangle

def address (tile : QuarterRectangle) (offset : ℕ) : ℕ := offset+4*(tile.leftEnd+tile.rightEnd)

def Admissible (tile : QuarterRectangle) (z : ℕ) : Prop :=
  z ≤ tile.leftStart ∧ tile.leftStart < tile.leftEnd ∧ tile.rightStart < tile.rightEnd ∧
    ((tile.leftStart=tile.rightStart ∧ tile.leftEnd=tile.rightEnd) ∨ tile.leftEnd ≤ tile.rightStart)

noncomputable def primes (tile : QuarterRectangle) : Finset (ℕ×ℕ) :=
  (FinePrimeMass.block (4*tile.leftStart) (4*tile.leftEnd) ×ˢ
    FinePrimeMass.block (4*tile.rightStart) (4*tile.rightEnd)).filter (fun r => r.1<r.2)

def credit (tile : QuarterRectangle) (t : Table) (offset z J Y : ℕ) : ℕ :=
  rectanglePairCreditWord t (4*(tile.leftEnd-tile.leftStart)) (4*(tile.rightEnd-tile.rightStart))
    offset z J Y (4*tile.leftStart) (4*tile.rightStart)
    (groupedMassWord tile.leftStart tile.leftEnd) (groupedMassWord tile.rightStart tile.rightEnd)

def creditAt (tile : QuarterRectangle) (t : Table) (v offset z J Y : ℕ) : ℕ :=
  rectanglePairCreditAt t v (4*(tile.leftEnd-tile.leftStart)) (4*(tile.rightEnd-tile.rightStart))
    offset z J Y (4*tile.leftStart) (4*tile.rightStart)
    (groupedMassWord tile.leftStart tile.leftEnd) (groupedMassWord tile.rightStart tile.rightEnd)

theorem creditAt_sound (theta : Theta4) (ratio : QuarterVolumeRatio)
    {n A offset z J Y limit cut : ℕ} {t : Table} {tile : QuarterRectangle}
    (hn : 2 ≤ n) (hz : 160 ≤ z) (valid : tile.Admissible z)
    (yp : 0 < Y) (jy : Y ≤ J) (live : tile.address offset < limit)
    (enough : tile.leftEnd ≤ cut) (table : Bounds offset n A limit (quarterPrefix cut) t) :
    (tile.creditAt t cut offset z J Y:ℝ)*Y*halfTableVolume n z ≤
      (scale:ℝ)*∑ r∈tile.primes,SieveMass.pairRefundMass n A J Y r := by
  rcases tile with ⟨a,v,b,w⟩
  change z ≤ a ∧ a < v ∧ b < w ∧ ((a=b ∧ v=w) ∨ v ≤ b) at valid
  change offset+4*(v+w) < limit at live
  change v ≤ cut at enough
  obtain ⟨az,av,bw,order⟩ := valid
  have ab : a ≤ b := by rcases order with ⟨same,_⟩ | separated <;> omega
  have side (a v : ℕ) (h : a ≤ v) : 4*a+4*(v-a)=4*v := by omega
  have cutoff : rangePairCutoff (4*(v-a)) (4*a) = v := by unfold rangePairCutoff; omega
  have index : rectanglePairAddress (4*(v-a)) (4*(w-b)) offset (4*a) (4*b) = offset+4*(v+w) := by
    unfold rectanglePairAddress
    omega
  have orientation : (4*a=4*b ∧ 4*(v-a)=4*(w-b) ∧ groupedMassWord a v=groupedMassWord b w) ∨
      4*a+4*(v-a) ≤ 4*b := by
    rcases order with ⟨rfl,rfl⟩ | separated
    · exact Or.inl ⟨rfl,rfl,rfl⟩
    · exact Or.inr (by omega)
  have raw := rectanglePairCreditAt_sound (a:=4*a) (b:=4*b) (d:=4*(v-a)) (e:=4*(w-b))
    ratio hn hz (by omega) (by omega) orientation
    (by rw [side a v av.le]; exact groupedMassWord_sound theta (hz.trans az) av.le)
    (by rw [side b w bw.le]; exact groupedMassWord_sound theta (hz.trans (az.trans ab)) bw.le)
    yp jy (by rwa [index]) (by rwa [cutoff]) table
  simpa only [creditAt,primes,rectanglePairs,side a v av.le,side b w bw.le] using raw

theorem credit_sound (theta : Theta4) (ratio : QuarterVolumeRatio)
    {n A offset z J Y limit : ℕ} {t : Table} {tile : QuarterRectangle}
    (hn : 2 ≤ n) (hz : 160 ≤ z) (valid : tile.Admissible z)
    (yp : 0 < Y) (jy : Y ≤ J) (live : tile.address offset < limit)
    (table : Bounds offset n A limit (quarterPrefix tile.leftEnd) t) :
    (tile.credit t offset z J Y:ℝ)*Y*halfTableVolume n z ≤
      (scale:ℝ)*∑ r∈tile.primes,SieveMass.pairRefundMass n A J Y r := by
  have eq : rangePairCutoff (4*(tile.leftEnd-tile.leftStart)) (4*tile.leftStart)=tile.leftEnd := by
    have order := valid.2.1
    unfold rangePairCutoff
    omega
  unfold credit rectanglePairCreditWord
  rw [eq]
  exact creditAt_sound theta ratio hn hz valid yp jy live le_rfl table

theorem prime_order {tile : QuarterRectangle} {z : ℕ} (hz : 160 ≤ z) (valid : tile.Admissible z)
    {r : ℕ×ℕ} (member : r∈tile.primes) :
    r.1.Prime ∧ r.2.Prime ∧ r.1<r.2 ∧ boundary z ≤ (r.1:ℝ) := by
  rcases tile with ⟨a,v,b,w⟩
  change z ≤ a ∧ a < v ∧ b < w ∧ ((a=b ∧ v=w) ∨ v ≤ b) at valid
  obtain ⟨az,av,bw,ordering⟩ := valid
  have ab : a ≤ b := by rcases ordering with ⟨same,_⟩ | separated <;> omega
  obtain ⟨prod,less⟩ := mem_filter.mp member
  obtain ⟨lp,rp⟩ := mem_product.mp prod
  have p := (FinePrimeMass.mem_block (show 16 < 4*a by omega) (show 4*a ≤ 4*v by omega)).mp lp
  have q := (FinePrimeMass.mem_block (show 16 < 4*b by omega) (show 4*b ≤ 4*w by omega)).mp rp
  exact ⟨p.1,q.1,less,(FineD9.boundary_quarter z ▸ FineD9.boundary_mono (by omega : 4*z ≤ 4*a)).trans p.2.1⟩

def Separated (s t : QuarterRectangle) : Prop :=
  s.leftEnd ≤ t.leftStart ∨ t.leftEnd ≤ s.leftStart ∨
    s.rightEnd ≤ t.rightStart ∨ t.rightEnd ≤ s.rightStart

theorem disjoint {s t : QuarterRectangle} (apart : Separated s t) : Disjoint s.primes t.primes := by
  apply disjoint_left.mpr
  intro r hs ht
  obtain ⟨sl,sr⟩ := mem_product.mp (mem_filter.mp hs).1
  obtain ⟨tl,tr⟩ := mem_product.mp (mem_filter.mp ht).1
  have excluded {a b c d p : ℕ} (h : b ≤ c) (x : p ∈ FinePrimeMass.block (4*a) (4*b))
      (y : p ∈ FinePrimeMass.block (4*c) (4*d)) : False := by
    have xhi := (mem_Ioc.mp (mem_filter.mp x).1).2
    have ylo := (mem_Ioc.mp (mem_filter.mp y).1).1
    exact (lt_irrefl p) ((xhi.trans (Nat.floor_mono (boundary_mono (by omega : 4*b ≤ 4*c)))).trans_lt ylo)
  rcases apart with a | b | c | d
  · exact excluded a sl tl
  · exact excluded b tl sl
  · exact excluded c sr tr
  · exact excluded d tr sr

private theorem sum_from_tiles {n A z J Y : ℕ} (hA : 1 ≤ A) (hz : 160 ≤ z)
    (tiles : Finset QuarterRectangle) (word : QuarterRectangle → ℕ)
    (valid : ∀ tile∈tiles, tile.Admissible z)
    (apart : (↑tiles : Set QuarterRectangle).Pairwise Separated)
    (bounds : ∀ tile∈tiles, (word tile:ℝ)*Y*halfTableVolume n z ≤
      (scale:ℝ)*∑ r∈tile.primes,SieveMass.pairRefundMass n A J Y r) :
    ((∑ tile∈tiles, word tile : ℕ):ℝ)*Y*halfTableVolume n z ≤
      (scale:ℝ)*∑ m∈halfSupport n A (boundary z), halfTent n A m * refund (J:ℝ) Y m := by
  let pairs := tiles.biUnion primes
  have noOverlap : Set.PairwiseDisjoint (↑tiles : Set QuarterRectangle) primes :=
    fun _ hs _ ht ne => disjoint (apart hs ht ne)
  have bill : ((∑ tile∈tiles, word tile : ℕ):ℝ)*Y*halfTableVolume n z ≤
      (scale:ℝ)*∑ r∈pairs,SieveMass.pairRefundMass n A J Y r := by
    rw [Nat.cast_sum,sum_mul,sum_mul,mul_sum, show pairs=tiles.biUnion primes by rfl, sum_biUnion noOverlap]
    exact sum_le_sum fun tile ht => by simpa only [mul_sum] using bounds tile ht
  refine bill.trans (mul_le_mul_of_nonneg_left
    (SieveMass.actual_refund (n:=n) hA (boundary z) J Y pairs (fun r => (r.1:ℝ)+1)
      (fun r => max 0 ((J:ℝ)-Y-(score r.1+score r.2))) ?_) (by positivity))
  intro r hr
  obtain ⟨tile,ht,member⟩ := mem_biUnion.mp hr
  obtain ⟨p,q,less,cutoff⟩ := prime_order hz (valid tile ht) member
  exact ⟨p,q,less,cutoff,by linarith,le_rfl⟩

/-- The rounded credits of a separated mesh apply to the actual half-window refund. -/
theorem credit_sum_sound (theta : Theta4) (ratio : QuarterVolumeRatio)
    {n A offset z J Y limit : ℕ} (hn : 2 ≤ n) (hA : 1 ≤ A) (hz : 160 ≤ z)
    (yp : 0 < Y) (jy : Y ≤ J) (tiles : Finset QuarterRectangle) (t : ℕ → Table)
    (valid : ∀ tile∈tiles, tile.Admissible z ∧ tile.address offset < limit)
    (apart : (↑tiles : Set QuarterRectangle).Pairwise Separated)
    (table : ∀ tile∈tiles, Bounds offset n A limit (quarterPrefix tile.leftEnd) (t tile.leftEnd)) :
    ((∑ tile∈tiles, tile.credit (t tile.leftEnd) offset z J Y : ℕ):ℝ)*Y*halfTableVolume n z ≤
      (scale:ℝ)*∑ m∈halfSupport n A (boundary z), halfTent n A m * refund (J:ℝ) Y m :=
  sum_from_tiles hA hz tiles _ (fun p hp => (valid p hp).1) apart (fun p hp =>
    credit_sound theta ratio hn hz (valid p hp).1 yp jy (valid p hp).2 (table p hp))

/-- A common checkpoint map allows several left cells to share a later
physical table at their corresponding larger cutoff. -/
theorem creditAt_sum_sound (theta : Theta4) (ratio : QuarterVolumeRatio)
    {n A offset z J Y limit : ℕ} (hn : 2 ≤ n) (hA : 1 ≤ A) (hz : 160 ≤ z)
    (yp : 0 < Y) (jy : Y ≤ J) (tiles : Finset QuarterRectangle) (t : ℕ → Table)
    (cut : ℕ → ℕ)
    (valid : ∀ tile∈tiles, tile.Admissible z ∧ tile.address offset < limit ∧ tile.leftEnd ≤ cut tile.leftEnd)
    (apart : (↑tiles : Set QuarterRectangle).Pairwise Separated)
    (table : ∀ tile∈tiles, Bounds offset n A limit
      (quarterPrefix (cut tile.leftEnd)) (t (cut tile.leftEnd))) :
    ((∑ tile∈tiles, tile.creditAt (t (cut tile.leftEnd)) (cut tile.leftEnd) offset z J Y:ℕ):ℝ)*Y*
      halfTableVolume n z ≤ (scale:ℝ)*∑ m∈halfSupport n A (boundary z),
        halfTent n A m * refund (J:ℝ) Y m :=
  sum_from_tiles hA hz tiles _ (fun p hp => (valid p hp).1) apart (fun p hp =>
    creditAt_sound theta ratio hn hz (valid p hp).1 yp jy (valid p hp).2.1 (valid p hp).2.2 (table p hp))

end QuarterRectangle

#print axioms groupedMassWord_sound
#print axioms QuarterRectangle.credit_sound
#print axioms QuarterRectangle.creditAt_sound
#print axioms QuarterRectangle.prime_order
#print axioms QuarterRectangle.credit_sum_sound

end OppermannP2.FineD9
