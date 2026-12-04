import OppermannP2.D9GroupedPair

/-! Affine lower refunds from one set of physical quarter-cell readouts. -/

namespace OppermannP2.FineD9.QuarterRectangle

open Finset
open HalfTable (Table scale)

private def numerator (tile : QuarterRectangle) (t : Table) (offset z : ℕ) : ℕ :=
  groupedMassWord tile.leftStart tile.leftEnd *
    (groupedMassWord tile.rightStart tile.rightEnd -
      (if tile.leftStart=tile.rightStart then maxReciprocalWord (4*tile.leftStart) else 0)) *
    (scale-t false (tile.address offset)) * z * 27^4

private def denominator (tile : QuarterRectangle) (cutoff Y : ℕ) : ℕ :=
  scale^2*cutoff*(27^4+11)*Y*(if tile.leftStart=tile.rightStart then 2 else 1)

def growthAt (tile : QuarterRectangle) (t : Table) (cutoff offset z Y : ℕ) : ℕ :=
  tile.numerator t offset z / tile.denominator cutoff Y

private theorem creditAt_eq {tile : QuarterRectangle} {z : ℕ} (valid : tile.Admissible z)
    (t : Table) (cutoff offset J Y : ℕ) :
    tile.creditAt t cutoff offset z J Y =
      tile.numerator t offset z*(J-Y-(tile.leftEnd+tile.rightEnd))/tile.denominator cutoff Y := by
  rcases tile with ⟨a,v,b,w⟩
  change _ ∧ a<v ∧ b<w ∧ _ at valid
  obtain ⟨_,av,bw,_⟩ := valid
  have left : 4*a+4*(v-a)=4*v := by omega
  have right : 4*b+4*(w-b)=4*w := by omega
  have gap : 4*(J-Y)-(4*v+4*w)=4*(J-Y-(v+w)) := by omega
  have diag : 4*a=4*b ↔ a=b := by omega
  have addr : rectanglePairAddress (4*(v-a)) (4*(w-b)) offset (4*a) (4*b) = offset+4*(v+w) := by
    unfold rectanglePairAddress
    omega
  simp only [creditAt,rectanglePairCreditAt,left,right,gap,diag,addr,numerator,denominator,address]
  let N := groupedMassWord a v*(groupedMassWord b w-(if a=b then maxReciprocalWord (4*a) else 0))*
    (scale-t false (offset+4*(v+w)))*z*27^4
  let D := scale^2*cutoff*(27^4+11)
  let g := J-Y-(v+w)
  let factor : ℕ := if a=b then 2 else 1
  change N*(4*g)/(D*4*Y*factor)=N*g/(D*Y*factor)
  rw [show N*(4*g)=4*(N*g) by ring,show D*4*Y*factor=4*(D*Y*factor) by ring,
    Nat.mul_div_mul_left _ _ (by decide : 0<4)]

private theorem floor_growth (N D s addend : ℕ) (positive : 0<D) :
    N*s/D+addend*(N/D) ≤ N*(s+addend)/D := by
  apply (Nat.le_div_iff_mul_le positive).mpr
  calc
    _ = (N*s/D)*D+addend*((N/D)*D) := by ring
    _ ≤ N*s+addend*N := Nat.add_le_add (Nat.div_mul_le_self ..)
      (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..))
    _ = _ := by ring

/-- A tile using a checked cutoff retains its original credit and one rounded
increment per score. -/
theorem creditAt_grows {tile : QuarterRectangle} {z J₀ J Y cutoff : ℕ}
    (valid : tile.Admissible z) (cp : 0<cutoff) (yp : 0<Y)
    (used : Y+tile.leftEnd+tile.rightEnd ≤ J₀) (later : J₀ ≤ J)
    (t : Table) (offset : ℕ) :
    tile.creditAt t cutoff offset z J₀ Y+(J-J₀)*tile.growthAt t cutoff offset z Y ≤
      tile.creditAt t cutoff offset z J Y := by
  rw [creditAt_eq valid,creditAt_eq valid,growthAt]
  have shift : J-Y-(tile.leftEnd+tile.rightEnd) = J₀-Y-(tile.leftEnd+tile.rightEnd)+(J-J₀) := by omega
  rw [shift]
  have factor : 0<(if tile.leftStart=tile.rightStart then 2 else 1 : ℕ) := by split <;> decide
  have qpos : 0<scale := by decide
  apply floor_growth
  unfold denominator
  positivity

theorem meshAt_grows {tiles : Finset QuarterRectangle} (t : ℕ → Table) (cutoff : ℕ → ℕ)
    (offset z J₀ J Y : ℕ) (yp : 0<Y) (later : J₀ ≤ J)
    (used : ∀ tile∈tiles, tile.Admissible z ∧ tile.leftEnd ≤ cutoff tile.leftEnd ∧
      Y+tile.leftEnd+tile.rightEnd ≤ J₀) :
    (∑ tile∈tiles,tile.creditAt (t (cutoff tile.leftEnd)) (cutoff tile.leftEnd) offset z J₀ Y)+
      (J-J₀)*(∑ tile∈tiles,tile.growthAt (t (cutoff tile.leftEnd)) (cutoff tile.leftEnd) offset z Y) ≤
      (∑ tile∈tiles,tile.creditAt (t (cutoff tile.leftEnd)) (cutoff tile.leftEnd) offset z J Y) := by
  rw [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro tile h
  obtain ⟨valid,cap,room⟩ := used tile h
  exact creditAt_grows valid ((Nat.zero_le _).trans_lt (valid.2.1.trans_le cap)) yp room later (t _) offset

def growth (tile : QuarterRectangle) (t : Table) (offset z Y : ℕ) : ℕ :=
  tile.growthAt t tile.leftEnd offset z Y

theorem credit_eq_creditAt {tile : QuarterRectangle} {z : ℕ} (valid : tile.Admissible z)
    (t : Table) (offset J Y : ℕ) :
    tile.credit t offset z J Y=tile.creditAt t tile.leftEnd offset z J Y := by
  rcases tile with ⟨a,v,b,w⟩
  have h : a < v := valid.2.1
  have cutoff : rangePairCutoff (4*(v-a)) (4*a)=v := by unfold rangePairCutoff; omega
  unfold credit creditAt rectanglePairCreditWord rectanglePairCreditAt
  dsimp only
  rw [cutoff]

theorem credit_grows {tile : QuarterRectangle} {z J₀ J Y : ℕ} (valid : tile.Admissible z)
    (yp : 0<Y) (used : Y+tile.leftEnd+tile.rightEnd ≤ J₀) (later : J₀ ≤ J)
    (t : Table) (offset : ℕ) :
    tile.credit t offset z J₀ Y+(J-J₀)*tile.growth t offset z Y ≤ tile.credit t offset z J Y := by
  rw [credit_eq_creditAt valid,credit_eq_creditAt valid,growth]
  exact creditAt_grows valid ((Nat.zero_le _).trans_lt valid.2.1) yp used later t offset

theorem mesh_grows {tiles : Finset QuarterRectangle} (t : ℕ → Table) (offset z J₀ J Y : ℕ)
    (yp : 0<Y) (later : J₀ ≤ J)
    (used : ∀ tile∈tiles, tile.Admissible z ∧ Y+tile.leftEnd+tile.rightEnd ≤ J₀) :
    (∑ tile∈tiles,tile.credit (t tile.leftEnd) offset z J₀ Y)+
      (J-J₀)*(∑ tile∈tiles,tile.growth (t tile.leftEnd) offset z Y) ≤
      (∑ tile∈tiles,tile.credit (t tile.leftEnd) offset z J Y) := by
  rw [mul_sum,←sum_add_distrib]
  exact sum_le_sum fun tile h => credit_grows (used tile h).1 yp (used tile h).2 later (t _) offset

#print axioms mesh_grows
#print axioms meshAt_grows

end OppermannP2.FineD9.QuarterRectangle
