module

public import LegendreP2.JointPrimeBank26
public import LegendreP2.JointPrimeMassChunks

@[expose] public section

namespace LegendreP2.Joint.PrimeSegments
open CompletePrimes Finset FiniteSieve
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000

/-- Intersection of a real-score window, rounded to integer endpoints, with
the boundary of a 4096-integer cell. -/
def boundary (a b j : ℕ) := min b (max a (j*4096))

def piece (a b j : ℕ) : Total :=
  let start:=(j/256)*blockWidth
  let l:=boundary a b j
  let h:=boundary a b (j+1)
  let c:=countBits 9 ((bitsAt (j/256) >>> (l-start))%2^(h-l))
  atomic c (j*4096) ((j+1)*4096)

theorem piece_sound {a b j : ℕ} (lo : 2^22≤a) (hi : b≤2^26) (ab : a<b)
    (first : a/4096≤j) (last : j≤(b-1)/4096) :
    Encloses (boundary a b j) (boundary a b (j+1)) (piece a b j) := by
  let l:=boundary a b j
  let h:=boundary a b (j+1)
  let start:=j/256*blockWidth
  have ls : j*4096≤l := by dsimp [l,boundary];omega
  have he : h≤(j+1)*4096 := by dsimp [h,boundary];omega
  have lh : l≤h := by dsimp [l,h,boundary];omega
  have sl : start≤l := by dsimp [start,blockWidth];omega
  have last' : h≤start+blockWidth := by dsimp [start,blockWidth];omega
  have eb : 4≤j/256 := by omega
  have rb : j/256<64 := by omega
  have real:=@atomic_count start blockWidth (l-start) (h-start) 9
    (by dsimp [start,blockWidth];omega) (by dsimp [start,blockWidth];omega)
    (by omega) (by omega) (by omega)
  have diff : h-start-(l-start)=h-l := by omega
  rw [diff,show start+(l-start)=l by omega,show start+(h-start)=h by omega] at real
  change countBits 9 ((atBlock (j/256) >>> (l-start))%2^(h-l))=_ at real
  rw [all_bits _ eb rb] at real
  exact enclose_atomic (by omega) ls he real

/-- Recursively combine the disjoint cells. This definition is balanced so the
kernel can verify thousands of cells without a linear-depth reduction. -/
def fold (a b j : ℕ) : ℕ→Total
  | 0=>⟨0,0,0⟩
  | 1=>piece a b j
  | n+2=>
    let m:=(n+2)/2
    (fold a b j m).add (fold a b (j+m) (n+2-m))
termination_by n=>n

theorem fold_sound {a b : ℕ} (lo : 2^22≤a) (hi : b≤2^26) (ab : a<b) (n j : ℕ)
    (first : a/4096≤j) (last : j+n≤(b-1)/4096+1) :
    Encloses (boundary a b j) (boundary a b (j+n)) (fold a b j n) := by
  induction n using Nat.strong_induction_on generalizing j with
  | h n ih =>
    match n with
    | 0 =>
      rw [fold];simp only [Nat.add_zero]
      constructor <;> simp [primesBetween]
    | 1 =>
      rw [fold];exact piece_sound lo hi ab first (by omega)
    | n+2 =>
      rw [fold]
      let m:=(n+2)/2
      have l:=ih m (by dsimp [m];omega) j first (by dsimp [m];omega)
      have r:=ih (n+2-m) (by dsimp [m];omega) (j+m) (by omega) (by dsimp [m];omega)
      rw [show j+m+(n+2-m)=j+(n+2) by dsimp [m];omega] at r
      exact join (by dsimp [boundary];omega) (by dsimp [m,boundary];omega) l r

def total (a b : ℕ) := fold a b (a/4096) ((b-1)/4096+1-a/4096)

theorem total_sound {a b : ℕ} (lo : 2^22≤a) (hi : b≤2^26) (ab : a<b) :
    Encloses a b (total a b) := by
  let j:=a/4096
  let n:=(b-1)/4096+1-j
  have h:=fold_sound lo hi ab n j le_rfl (by dsimp [n,j];omega)
  rwa [show boundary a b j=a by dsimp [boundary,j];omega,
    show boundary a b (j+n)=b by dsimp [boundary,n,j];omega] at h

end
end LegendreP2.Joint.PrimeSegments
