module

public import LegendreP2.BuchstabRowChecks
public meta import LegendreP2.BuchstabTwoCut

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.FiniteSieve.BuchstabRead
open BuchstabTwoCut

def scanFrom (f : ℕ→ℕ) (a : ℕ) : ℕ→ℕ×ℕ→ℕ×ℕ
  | 0, q => q
  | n+1,q =>
    let suffix := scanFrom f (a+1) n q
    let mx := max (f a) suffix.1
    (mx,suffix.2+Elementary.up mx (2816+a))

theorem scanFrom_zero (f : ℕ→ℕ) (a n : ℕ) : scanFrom f a n (0,0)=tailScan f a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [scanFrom,tailScan,ih]

private theorem scan_split (f : ℕ→ℕ) (a m n : ℕ) (q : ℕ×ℕ) :
    scanFrom f a (m+n) q = scanFrom f a m (scanFrom f (a+m) n q) := by
  induction m generalizing a with
  | zero => simp [scanFrom]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [scanFrom,ih]
    rw [show a+1+m=a+(m+1) by omega]

noncomputable def fees (low e : ℕ) (j : ℕ) : ℕ :=
  stageFee (fun k=>shiftTable (13048-low) (table k)) (2*(e+8)) (e-48) 18
    (fun k=>e-48-k) [19,20,21,22,23,24] j

def ScanCert (f : ℕ→ℕ) (a n : ℕ) (q v : ℕ×ℕ) : Prop := scanFrom f a n q=v

theorem merge {f : ℕ→ℕ} {a n m b len : ℕ} {q h v : ℕ×ℕ}
    (he : a+m=b) (hn : m+n=len) (right : ScanCert f b n q h) (left : ScanCert f a m h v) :
    ScanCert f a len q v := by
  subst b len
  unfold ScanCert at *
  rw [scan_split,right,left]

noncomputable def input (low e : ℕ) (j : ℕ) := fees low e (2816+j)

noncomputable def chargeTest (low e : ℕ) (q : ℕ×ℕ) : Bool :=
  let tab := shiftTable (13048-low) (table 18)
  let Y := e-48
  let lam := 3*Y-2*(e+8)
  let base := -ceilZ (tab.neg 0*lam) Y
  let top := q.2+Elementary.up (400000*q.1) ((69*22)^3)
  decide (0<base-smallFee (fees low e) (SimdReadData.flatBins 18) -top-
    Elementary.up (lam*spanSquareCost Grid.Q (2^18) low e) Y)

abbrev Valid (low e : ℕ) : Prop := 0<multiSpanNet (fun k=>shiftTable (13048-low) (table k)) low e (SimdReadData.flatBins 18)

theorem valid_of_scan {low e k : ℕ} {q : ℕ×ℕ}
    (len : e-48-2816=k) (proof : ScanCert (input low e) 0 k (0,0) q)
    (test : chargeTest low e q=true) : Valid low e := by
  rw [←len] at proof
  unfold ScanCert at proof
  rw [scanFrom_zero] at proof
  change tailScan (fun j=>fees low e (2816+j)) 0 (e-48-2816)=q at proof
  unfold Valid multiSpanNet highFee
  change 0 < -ceilZ ((shiftTable (13048-low) (table 18)).neg 0*((3*(e-48)-2*(e+8):ℕ):ℤ)) (e-48) -
    smallFee (fees low e) (SimdReadData.flatBins 18) -
    ((tailScan (fun j=>fees low e (2816+j)) 0 (e-48-2816)).2 +
      Elementary.up (400000*(tailScan (fun j=>fees low e (2816+j)) 0 (e-48-2816)).1) ((69*22)^3):ℕ) - _
  rw [proof]
  exact of_decide_eq_true test

open Lean Meta Elab Term

private def calcFee (a : Array (Array ℕ)) (low e k : ℕ) : ℕ := Id.run do
  let Y := e-48
  let J := 2*(e+8)
  let s := k+1+(13048-low)
  let mut w := Y-k
  let mut v := 0
  for i in [0:6] do
    let next := rebate J Y (128*(19+i)) k
    v := v+Elementary.up ((a[i]!)[s]!*(w-next)) Y
    w := next
  return v+Elementary.up ((a[6]!)[s]!*w) Y

private def exprPair (p : ℕ×ℕ) := mkAppN (mkConst ``Prod.mk [.zero,.zero]) #[
  mkConst ``Nat,mkConst ``Nat,mkNatLit p.1,mkNatLit p.2]

private partial def trace (tag : Name) (f : Expr) (states : Array (ℕ×ℕ)) (a len : ℕ) : TermElabM Expr := do
  let tail := exprPair states[a+len]!
  let val := exprPair states[a]!
  let claim := mkAppN (mkConst ``ScanCert) #[f,mkNatLit a,mkNatLit len,tail,val]
  let proof ← if len≤32 then mkEqRefl val else do
    let m := len/2
    let j := a+m
    let r ← trace tag f states j (len-m)
    let l ← trace tag f states a m
    pure (mkAppN (mkConst ``merge) #[f,mkNatLit a,mkNatLit (len-m),mkNatLit m,mkNatLit j,
      mkNatLit len,tail,exprPair states[j]!,val,←mkEqRefl (mkNatLit j),←mkEqRefl (mkNatLit len),r,l])
  let name := Name.str tag s!"scan{a}_{len}"
  addDecl (.thmDecl {name,type:=claim,value:=proof,levelParams:=[]})
  return mkConst name

elab "buchstabSpan% " tag:ident " [" low:num "," high:num "]" : term => do
  let low := low.getNat
  let e := high.getNat
  let some dir := (System.FilePath.mk (←getFileName)).parent | throwError "missing source path"
  let bytes ← IO.FS.readBinFile (dir / ".." / "simd-data" / "buchstab-snapshots.bin")
  let size := 13688
  unless bytes.size==17*2*size*7 do throwError "incorrect snapshot size"
  let mut array := #[]
  for k in [18:25] do
    let base := 2*(k-8)*size
    let mut row := #[]
    for j in [:size] do
      let mut v := 0
      for b in [:7] do
        v := v ||| (bytes[7*(base+j)+b]!.toNat <<< (8*b))
      row := row.push v
    array := array.push row
  let K := e-48-2816
  let mut q := (0,0)
  let mut states := Array.replicate (K+1) q
  for j in [:K] do
    let k := K-1-j
    let mx := max q.1 (calcFee array low e (2816+k))
    q := (mx,q.2+Elementary.up mx (2816+k))
    states := states.set! k q
  let f := mkApp2 (mkConst ``input) (mkNatLit low) (mkNatLit e)
  let p ← trace ((←getCurrNamespace)++tag.getId) f states 0 K
  return mkAppN (mkConst ``valid_of_scan) #[mkNatLit low,mkNatLit e,mkNatLit K,exprPair q,
    ←mkEqRefl (mkNatLit K),p,←mkEqRefl (mkConst ``Bool.true)]

end LegendreP2.FiniteSieve.BuchstabRead
