module

public import LegendreP2.GreavesWheelGridEnvelope

@[expose] public section

namespace LegendreP2.Greaves.Wheel
set_option maxHeartbeats 650000
set_option maxRecDepth 6000

structure Band where
  low : ℕ
  high : ℕ
deriving Repr, Inhabited

def Band.covers (l r : Band) : Prop := l.low≤r.low ∧ r.high≤l.high
instance (l r : Band) : Decidable (l.covers r) := by unfold Band.covers;infer_instance

theorem Band.self (l : Band) : l.covers l := ⟨le_rfl,le_rfl⟩
theorem Band.chain {l m r : Band} (lm : l.covers m) (mr : m.covers r) : l.covers r :=
  ⟨lm.1.trans mr.1,mr.2.trans lm.2⟩

inductive Bands where
  | leaf (bound : Band)
  | split (cut : ℕ) (left right : Bands)

def Bands.get : Bands→ℕ→Band
  | .leaf t,_ => t
  | .split k l r,j => if j<k then l.get j else r.get j

def blendNat (a b v : ℕ) := (64-v)*a+v*b

def bandCells (q : ℕ) (l u : ℕ→ℕ) (a b : ℕ) (v : Band) : Bool := Id.run do
  let k:=a/64
  let l₀:=l k;let l₁:=l (k+1);let u₀:=u k;let u₁:=u (k+1)
  return decide (k=b/64) && (List.range (b+1-a)).all fun i=>
    let j:=a+i
    decide (v.low*(j+1)^2≤q*128*blendNat l₀ l₁ (j%64) ∧
      q*128*blendNat u₀ u₁ (j%64+1)≤v.high*j^2)

def Bands.check (q : ℕ) (l u : ℕ→ℕ) : Bands→ℕ→ℕ→Bool
  | .leaf v,a,b=>bandCells q l u a b v
  | .split k t s,a,b=>decide (a<k ∧ k≤b) && t.check q l u a (k-1) && s.check q l u k b &&
    decide ((t.get (k-1)).covers (s.get k))

private theorem next_blend (f : ℕ→ℕ) (j : ℕ) :
    scaledNode f (j+1)=blendNat (f (j/64)) (f (j/64+1)) (j%64+1) := by
  by_cases last : j%64=63
  · have d : (j+1)/64=j/64+1 := by omega
    have m : (j+1)%64=0 := by omega
    simp [scaledNode,blendNat,d,m,last]
  · have d : (j+1)/64=j/64 := by omega
    have m : (j+1)%64=j%64+1 := by omega
    simp [scaledNode,blendNat,d,m]

def CellTest (q : ℕ) (l u : ℕ→ℕ) (v : Band) (j : ℕ) : Prop :=
  v.low*(j+1)^2≤q*128*scaledNode l j ∧ q*128*scaledNode u (j+1)≤v.high*j^2

private theorem segment_spec {q : ℕ} {l u : ℕ→ℕ} {a b : ℕ} {v : Band}
    (ok : bandCells q l u a b v=true) {j : ℕ} (aj : a≤j) (jb : j≤b) : CellTest q l u v j := by
  unfold bandCells at ok
  dsimp only [Id.run,pure,Bind.bind] at ok
  obtain ⟨eq,h⟩:=Bool.and_eq_true_iff.mp ok
  have d : j/64=a/64 := by have :=of_decide_eq_true eq;omega
  have step:=List.all_eq_true.mp h (j-a) (List.mem_range.mpr (by omega))
  have e : a+(j-a)=j := by omega
  rw [e] at step
  unfold CellTest
  rw [next_blend u j]
  change _*(_+1)^2≤q*128*blendNat (l (j/64)) (l (j/64+1)) (j%64) ∧ _
  rw [d]
  exact of_decide_eq_true step

theorem Bands.certifies {q : ℕ} {l u : ℕ→ℕ} (t : Bands) {a b : ℕ}
    (h : t.check q l u a b=true) :
    (∀j,a≤j→j≤b→CellTest q l u (t.get j) j) ∧
    ∀j k,a≤j→j≤k→k≤b→(t.get j).covers (t.get k) := by
  induction t generalizing a b with
  | leaf v => exact ⟨fun _ aj jb=>segment_spec h aj jb,fun _ _ _ _ _=>v.self⟩
  | split m t s it is' =>
    simp only [Bands.check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨am,mb⟩,lh⟩,rh⟩,join⟩:=h
    obtain ⟨cellL,orderL⟩:=it lh
    obtain ⟨cellR,orderR⟩:=is' rh
    constructor
    · intro j aj jb
      simp only [Bands.get]
      split_ifs with p
      · exact cellL j aj (by omega)
      · exact cellR j (by omega) jb
    · intro j k aj jk kb
      simp only [Bands.get]
      split_ifs with jm km km
      · exact orderL j k aj jk (by omega)
      · exact Band.chain (orderL j (m-1) aj (by omega) le_rfl) (Band.chain join (orderR m k le_rfl (by omega) kb))
      · omega
      · exact orderR j k (by omega) jk kb

end LegendreP2.Greaves.Wheel
