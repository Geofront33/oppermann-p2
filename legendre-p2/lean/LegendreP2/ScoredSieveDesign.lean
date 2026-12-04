module

public import LegendreP2.ScoredSievePartial
public import LegendreP2.NestedConclusion

@[expose] public section

namespace LegendreP2.ScoredSieve.Design
open Rosser Rosser.Groups NestedConclusion Real Finset
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 30000

def den : ℕ := 3813500*512
def U : ℕ := den*31/250
def Gnum : ℕ := den*11/20
def BE : ℕ := den*14/29
def TAU : ℕ := 2*BE-Gnum
def Vnum : ℕ := den*125/263
def left (k : ℕ) := if k≤512 then U+k*((TAU-U)/512) else TAU+(k-512)*((Vnum-TAU)/512)
def right (k : ℕ) := left (k+1)
def raw (i : ℕ) := min (Gnum-i) (2*BE-2*i)
def scale (i : ℕ) : ℝ := (i:ℝ)/den
def logFloor (k : ℕ) := left k*2500/den
def massUpper (k : ℕ) := Elementary.up (Q*(right k-left k)) (left k)+Elementary.up (5*Q) ((logFloor k)^3)
def weightUpper (k : ℕ) := Q-Q*263*left k/(125*den)
def massNum (k : ℕ) := Elementary.up (weightUpper k*massUpper k) Q

def delta := log 2/4
def height (t : ℝ) := min ((NestedModel.G:ℝ)-t) (2*(NestedModel.beta:ℝ)-2*t)
def ordinary (n cap : ℕ) := atThreshold cap (z n)
def time (n p : ℕ) := log p/L n
def baseLevel (n : ℕ) := ⌊(NestedModel.G:ℝ)*L n/delta⌋₊
def markLevel (n p : ℕ) := ⌊height (time n p)*L n/delta⌋₊
def charge (n p : ℕ) := (1-log p/log (y n))/(p:ℝ)

def main (n cap : ℕ) : ℝ :=
  let model:=Rosser.Groups.model (ordinary n cap)
  ((3-(NestedModel.b:ℝ))*model.lower (baseLevel n)-
    ∑p∈marked n,charge n p*model.upper (markLevel n p))/BlockSieve.V (sieving n)

theorem den_pos : (0:ℝ)<den := by norm_num [den]
theorem Q_pos : (0:ℝ)<Q := by norm_num [Q]
theorem delta_pos : 0<delta := div_pos (log_pos (by norm_num)) (by norm_num)
theorem u_scale : scale U=(NestedModel.u:ℝ) := by norm_num [scale,U,den,NestedModel.u]
theorem v_scale : scale Vnum=(NestedModel.v:ℝ) := by norm_num [scale,Vnum,den,NestedModel.v,NestedModel.b]
theorem g_scale : scale Gnum=(NestedModel.G:ℝ) := by norm_num [scale,Gnum,den,NestedModel.G]
theorem beta_scale : scale BE=(NestedModel.beta:ℝ) := by norm_num [scale,BE,den,NestedModel.beta]
theorem scale_mono : Monotone scale := fun _ _ h=>div_le_div_of_nonneg_right (Nat.cast_le.mpr h) den_pos.le

private theorem all_cells : ∀k : Fin 1024, U≤left k ∧ left k<right k ∧ right k≤Vnum ∧ 0<logFloor k
    ∧ Q*263*left k/(125*den)≤Q := by decide +kernel

theorem cells {k : ℕ} (hk : k<1024) : U≤left k ∧ left k<right k ∧ right k≤Vnum ∧
    0<logFloor k ∧ Q*263*left k/(125*den)≤Q := all_cells ⟨k,hk⟩

theorem scale_raw {j : ℕ} (hj : j≤Vnum) : scale (raw j)=height (scale j) := by
  have jg:=hj.trans (by decide : Vnum≤Gnum)
  have jb:=Nat.mul_le_mul_left 2 (hj.trans (by decide : Vnum≤BE))
  unfold raw
  change ((min (Gnum-j) (2*BE-2*j):ℕ):ℝ)/den=_
  rw [Nat.cast_min, Nat.cast_sub jg, Nat.cast_sub jb, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  unfold height
  rw [←g_scale,←beta_scale]
  unfold scale
  have d:=den_pos
  by_cases h : (Gnum:ℝ)-j≤2*(BE:ℝ)-2*j
  · rw [min_eq_left h,min_eq_left (by
      apply (div_le_div_iff_of_pos_right d).mpr at h
      simpa only [sub_div,mul_div_assoc] using h)]
    ring
  · rw [min_eq_right (le_of_not_ge h),min_eq_right (by
      have q:=(div_le_div_iff_of_pos_right d).mpr (le_of_not_ge h)
      simpa only [sub_div,mul_div_assoc] using q)]
    ring

theorem height_anti : Antitone height := by
  intro x y h
  exact min_le_min (by linarith) (by linarith)

theorem cover {t : ℝ} (u : (NestedModel.u:ℝ)≤t) (v : t<(NestedModel.v:ℝ)) :
    ∃k<1024,scale (left k)≤t ∧ t<scale (right k) := by
  have go (a : ℕ) (ha : a<1024) (top : t<scale (right a)) :
      ∃k≤a,scale (left k)≤t ∧ t<scale (right k) := by
    induction a with
    | zero=>exact ⟨0,le_rfl,by simpa only [show left 0=U by decide,u_scale] using u,top⟩
    | succ a ih=>
      by_cases cut : t<scale (right a)
      · obtain ⟨k,l,h⟩:=ih (by omega) cut;exact ⟨k,by omega,h⟩
      · exact ⟨a+1,le_rfl,le_of_not_gt cut,top⟩
  have endpt : right 1023=Vnum := by decide
  obtain ⟨k,le,hl,hr⟩:=go 1023 (by decide) (by simpa only [endpt,v_scale] using v)
  exact ⟨k,by omega,hl,hr⟩

theorem density_eq {n cap : ℕ} (fits : (z n)^4≤(2:ℝ)^cap) :
    Rosser.density ScoredSieve.mass (ordinary n cap)=BlockSieve.V (sieving n) := by
  let ss:=ordinary n cap
  have ident (A : List SieveStep) : Rosser.density ScoredSieve.mass A =
      ((A.map SieveStep.prime).map (fun p:ℕ=>1-(p:ℝ)⁻¹)).prod := by
    induction A with
    | nil=>rfl
    | cons s A ih=>simp only [density,List.map_cons,List.prod_cons,ih]
  have nd : (ss.map SieveStep.prime).Nodup :=
    (DyadicRosserSchedule.nd noClip cap).sublist ((List.filter_sublist ..).map _)
  have primes : (ss.map SieveStep.prime).toFinset=sieving n := by
    ext p
    simp only [List.mem_toFinset,ss,ordinary]
    rw [threshold_mem fits,sieving,Nat.mem_primesBelow,Nat.lt_ceil]
    exact and_comm
  rw [ident,←List.prod_toFinset _ nd,primes,BlockSieve.V]

end
end LegendreP2.ScoredSieve.Design
