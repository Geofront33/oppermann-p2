module

public import LegendreP2.DyadicMarkTraceChecked

@[expose] public section

namespace LegendreP2.DyadicBlockMachine.Trace
open Finset

structure RowFacts (a i : ℕ) : Prop where
  level : (row a i).level=(Fine.Quarter.Candidates.entry a i).1
  size : (row a i).size=((row a i).level+3)/4-2
  weight : (row a i).weight=weightNum 1027 (4*i)
  normal : (row a i).normal=Elementary.up (S*124*212) 400
  main : (row a i).main=PriceWords.times (DyadicPrimeMass.weightedUpper S (4*i) (4*i+4) 1027)
    (S+modelErrorQ (row a i).level)
  wordSum : (row a i).wordSum=∑r∈range (row a i).size,word a i r
  normalSum : (row a i).normalSum=∑r∈range (row a i).size,PriceWords.times (row a i).normal (word a i r)
  revised : (row a i).revised=(row a i).main+PriceWords.times (row a i).weight (row a i).normalSum
  budget : (row a i).revised≤Fine.Quarter.Candidates.fee a i
  density : ∀r<(row a i).size,rho a i r=densityAt (row a i).level r
  price : ∀r<(row a i).size,∀pos : 0 < i,
    (PriceWords.readMethod pos a (rho a i r) (method a i r)).word=word a i r

private theorem sumCells_eq (v : Row) (k : ℕ) :
    sumCells v k=(∑r∈range k,priceField (v.record r),
      ∑r∈range k,PriceWords.times v.normal (priceField (v.record r))) := by
  induction k with
  | zero => simp [sumCells]
  | succ k ih => simp only [sumCells,ih,sum_range_succ]

theorem facts_of_checked (all : rangeOK 0 732=true) {a i : ℕ}
    (a0 : 2096≤a) (a1 : a≤2099) (i0 : 53 ≤ i) (i1 : i≤235) : RowFacts a i := by
  let k:=(a-2096)*183+(i-53)
  have km : k∈List.range' 0 732 := by rw [List.mem_range'_1];dsimp [k];omega
  have h:=List.all_eq_true.mp all k km
  have div : 2096+k/183=a := by dsimp [k];omega
  have rem : 53+k%183=i := by dsimp [k];omega
  simp only [indexOK,div,rem,rowOK,Bool.and_eq_true] at h
  obtain ⟨summary,cells⟩:=h
  simp only [summaryOK,Bool.and_eq_true,decide_eq_true_eq] at summary
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨lv,sz⟩,w⟩,nrm⟩,main⟩,ws⟩,ns⟩,rv⟩,cap⟩:=summary
  rw [sumCells_eq] at ws ns
  refine ⟨lv,sz,w,nrm,main,ws,ns,rv,cap,?_,?_⟩
  · intro r hr
    have q:=List.all_eq_true.mp cells r (List.mem_range.mpr hr)
    simp only [cellOK,Bool.and_eq_true,decide_eq_true_eq] at q
    exact q.1
  · intro r hr pos
    have q:=List.all_eq_true.mp cells r (List.mem_range.mpr hr)
    simp only [cellOK,Bool.and_eq_true,decide_eq_true_eq] at q
    exact (price_eq pos (method a i r)).symm.trans q.2

def revisedBudget (a : ℕ) := ∑i∈Ico 53 236,(row a i).revised

def revisedTotal : ℕ → ℕ
  | 2096 => 8352831694289
  | 2097 => 8346625654930
  | 2098 => 8340460048544
  | 2099 => 8334300749158
  | _ => 0

def saved : ℕ → ℕ
  | 2096 => 645939600
  | 2097 => 649854979
  | 2098 => 661688413
  | 2099 => 674052204
  | _ => 0

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem totals {a : ℕ} (a0 : 2096≤a) (a1 : a≤2099) :
    revisedBudget a=revisedTotal a ∧
    revisedTotal a+saved a=Fine.Quarter.Candidates.budget a := by
  interval_cases a <;> decide +kernel

end LegendreP2.DyadicBlockMachine.Trace
