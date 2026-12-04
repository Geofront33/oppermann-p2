module

public import LegendreP2.GreavesFullWheelSeed
public import LegendreP2.DyadicQuarterFees

@[expose] public section

namespace LegendreP2.DyadicBlockMachine.Fine.Quarter
open Finset BlockSieve
open FiniteSieve (ceilZ ceilZ_bound)
open Greaves.Wheel.Full (positive negative primes classes)
set_option maxHeartbeats 600000
set_option maxRecDepth 10000
attribute [local irreducible] Greaves.Wheel.mass classes

private theorem rounded (z : ℤ) : (z:ℝ)/480≤((ceilZ z 480).toNat:ℝ) := by
  have p:=ceilZ_bound z (by decide : 0<480)
  have le : ceilZ z 480 ≤((ceilZ z 480).toNat:ℤ) := by omega
  exact (by simpa only [Nat.cast_ofNat] using p : (z:ℝ)/480≤(ceilZ z 480:ℝ)).trans
    (by exact_mod_cast le)

private theorem relative {M U L Q : ℝ} (qp : 0<Q) (up : Q*M≤U) (low : -(Q*M)≤L) :
    Q*(M/(480/2310)-1)≤(2310*U-480*Q)/480 ∧
      -(Q*(M/(480/2310)-1))≤(480*Q+2310*L)/480 := by
  constructor <;> linarith only [up,low]

private theorem wheel_ends {n d x : ℕ} (hn : 0<n) (hd : 0<d) (bound : (d:ℝ)/n≤(x:ℝ)/S) :
    -((wheelError false x:ℝ)/S)≤T n d primes/V primes-1 ∧
      T n d primes/V primes-1≤(wheelError true x:ℝ)/S := by
  let y:=(x+1)/2
  let a:ℝ:=(n:ℝ)/d
  let c:ℝ:=((n:ℝ)^2+n)/d
  have sp : 0<(S:ℝ) := by exact_mod_cast (by decide : 0<S)
  have dp : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have ap : 0<a := div_pos np dp
  have xy : (x:ℝ)≤2*y := by exact_mod_cast (show x≤2*y by dsimp [y];omega)
  have coord : (Grid.Q:ℝ)≤2*a*y := by
    have p:=(div_le_div_iff₀ np sp).mp bound
    have q:=mul_le_mul_of_nonneg_left xy np.le
    dsimp [a]
    rw [show 2*((n:ℝ)/d)*y=2*n*y/d by ring,le_div_iff₀ dp]
    change (S:ℝ)*d≤_
    nlinarith only [p,q]
  have out:=Greaves.Wheel.Full.ceilings ap c coord
  have dvis (p : ℕ) (hp : p∈primes) : p∣2310 := by
    simp only [primes,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> decide
  have eq:=wheel_mass n hn hd (by decide : 0<2310) primes dvis
  rw [←show classes=(Greaves.Wheel.residues 2310 primes).image (fun r : ℕ=>(r:ℤ)) by unfold classes;rfl] at eq
  change T n d primes=Greaves.Wheel.mass 2310 classes a c/a^2 at eq
  have ve : V primes=(480:ℝ)/2310 := by norm_num [V,primes]
  have ub : (S:ℝ)*T n d primes≤positive y := by rw [eq,←mul_div_assoc];exact out.1
  have lb : -((S:ℝ)*T n d primes)≤negative y := by rw [eq,←mul_div_assoc];exact out.2
  obtain ⟨u,l⟩:=relative sp ub lb
  have u':=rounded (2310*positive y-480*(S:ℤ))
  have l':=rounded (480*(S:ℤ)+2310*negative y)
  push_cast at u' l'
  rw [ve]
  change -(((ceilZ (480*(S:ℤ)+2310*negative y) 480).toNat:ℝ)/S)≤_ ∧
    _≤(((ceilZ (2310*positive y-480*(S:ℤ)) 480).toNat:ℝ)/S)
  rw [←neg_div,div_le_iff₀ sp,le_div_iff₀ sp]
  constructor <;> nlinarith only [l,u,l',u']

theorem accurate {n d x : ℕ} (hn : 0<n) (hd : 0<d) (bound : (d:ℝ)/n≤(x:ℝ)/S) :
    -((price false x:ℝ)/S)≤T n d (prefixPrimes 14)/V (prefixPrimes 14)-1 ∧
      T n d (prefixPrimes 14)/V (prefixPrimes 14)-1≤(price true x:ℝ)/S := by
  have standard:=wheel_accurate hn d x hd bound
  have extra:=wheel_ends hn hd bound
  have e : prefixPrimes 14=primes := first_prefix
  rw [←e] at extra
  have sp : (0:ℝ)≤S := Nat.cast_nonneg _
  unfold price
  rw [Nat.cast_min,Nat.cast_min,←min_div_div_right sp,←min_div_div_right sp]
  constructor
  · exact neg_le.mp (le_min (neg_le.mp standard.1) (neg_le.mp extra.1))
  · exact le_min standard.2 extra.2

end LegendreP2.DyadicBlockMachine.Fine.Quarter
