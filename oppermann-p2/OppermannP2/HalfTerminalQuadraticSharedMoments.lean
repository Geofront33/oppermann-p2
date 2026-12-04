import LegendreP2.TriangleBounds

/-! Integer summaries for a single common tail. -/

namespace OppermannP2.HalfTerminalQuadratic

open Finset LegendreP2.Elementary LegendreP2.FiniteTriangle

set_option Elab.async false
set_option maxRecDepth 18000

noncomputable def reciprocalMoment (base count power : ℕ) (raw : ℕ → ℕ) : ℝ :=
  ∑ j ∈ range count,(raw j:ℝ)/((base+j:ℕ):ℝ)^power

def rawVariation (raw : ℕ → ℕ) (count : ℕ) : ℕ :=
  ∑ j ∈ range count,(raw (j+1)-raw j)

theorem reciprocalMoment_split (base leftCount length power : ℕ) (raw : ℕ → ℕ) :
    reciprocalMoment base (leftCount+length) power raw =
      reciprocalMoment base leftCount power raw +
        reciprocalMoment (base+leftCount) length power (fun j => raw (leftCount+j)) := by
  simp only [reciprocalMoment,sum_range_add,Nat.add_assoc]

theorem rawVariation_split (raw : ℕ → ℕ) (leftCount length : ℕ) :
    rawVariation raw (leftCount+length) =
      rawVariation raw leftCount+rawVariation (fun j => raw (leftCount+j)) length := by
  simp only [rawVariation,sum_range_add,Nat.add_assoc]

structure SharedMoments where
  first : ℕ
  second : ℕ
  third : ℕ
  fourth : ℕ
  variation : ℕ
  deriving DecidableEq

def SharedMoments.add (a b : SharedMoments) : SharedMoments :=
  ⟨a.first+b.first,a.second+b.second,a.third+b.third,a.fourth+b.fourth,a.variation+b.variation⟩

def SharedMoments.scale : ℕ := 10^18

private def SharedMoments.entry (base : ℕ) (raw : ℕ → ℕ) (i : ℕ) : SharedMoments :=
  let numerator := raw i*scale
  let base := base+i
  ⟨up numerator base,numerator/base^2,up numerator (base^3),numerator/base^4,raw (i+1)-raw i⟩

def SharedMoments.sumFromAt (base : ℕ) (raw : ℕ → ℕ) (start : ℕ) : ℕ → SharedMoments
  | 0 => ⟨0,0,0,0,0⟩
  | count+1 => (sumFromAt base raw start count).add (entry base raw (start+count))

def SharedMoments.sumFrom := sumFromAt 9236

theorem SharedMoments.sumFromAt_split (base : ℕ) (raw : ℕ → ℕ) (start count tail : ℕ) :
    sumFromAt base raw start (count+tail) =
      (sumFromAt base raw start count).add (sumFromAt base raw (start+count) tail) := by
  induction tail with
  | zero =>
    cases sumFromAt base raw start count
    simp only [Nat.add_zero,sumFromAt,add]
  | succ tail ih =>
    change (sumFromAt base raw start (count+tail)).add (entry base raw (start+(count+tail))) =
      (sumFromAt base raw start count).add
        ((sumFromAt base raw (start+count) tail).add (entry base raw (start+count+tail)))
    rw [ih,←Nat.add_assoc start count tail]
    simp only [add,Nat.add_assoc]

theorem SharedMoments.sumFrom_split (raw : ℕ → ℕ) (start count tail : ℕ) :
    sumFrom raw start (count+tail) =
      (sumFrom raw start count).add (sumFrom raw (start+count) tail) :=
  sumFromAt_split 9236 raw start count tail

theorem SharedMoments.sumFromAt_shift (base : ℕ) (raw : ℕ → ℕ) (start count : ℕ) :
    sumFromAt base raw start count = sumFromAt (base+start) (fun j => raw (start+j)) 0 count := by
  induction count with
  | zero => rfl
  | succ count earlier =>
    simp only [sumFromAt,earlier,entry,Nat.zero_add,Nat.add_assoc]

theorem SharedMoments.joinAt {base : ℕ} {raw : ℕ → ℕ} {start count tail next : ℕ}
    {first second : SharedMoments} (nextAt : start+count=next)
    (left : sumFromAt base raw start count=first) (right : sumFromAt base raw next tail=second) :
    sumFromAt base raw start (count+tail)=first.add second := by
  rw [sumFromAt_split,left,nextAt,right]

/-- Check consecutive suffix summaries using only the newly exposed terms.
The last entry can use a separately checked summary for its remaining terms. -/
def SharedMoments.checkSuffixes (base limit stride : ℕ) (raw : ℕ → ℕ)
    (start : ℕ) : List SharedMoments → Bool
  | [] => true
  | current::rest =>
    match rest with
    | [] => sumFromAt base raw start (limit-start)==current
    | next::_ =>
      decide (start+stride ≤ limit) &&
        ((sumFromAt base raw start stride).add next==current) &&
        checkSuffixes base limit stride raw (start+stride) rest

theorem SharedMoments.checkSuffixes_sound {base limit stride start : ℕ} {raw : ℕ → ℕ}
    {records : List SharedMoments} {i : ℕ} {record : SharedMoments}
    (checked : checkSuffixes base limit stride raw start records=true)
    (found : records[i]?=some record) :
    sumFromAt base raw (start+i*stride) (limit-(start+i*stride))=record := by
  induction records generalizing start i record with
  | nil => simp at found
  | cons current rest recur =>
    cases rest with
    | nil =>
      cases i with
      | zero =>
        have same : current=record := by simpa using found
        simpa only [checkSuffixes,beq_iff_eq,Nat.zero_mul,Nat.add_zero,same] using checked
      | succ i => simp at found
    | cons next tail =>
      simp only [checkSuffixes,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at checked
      obtain ⟨⟨fits,edge⟩,remaining⟩ := checked
      cases i with
      | zero =>
        have same : current=record := by simpa using found
        have nextChecked := recur (start:=start+stride) (i:=0) (record:=next) remaining (by simp)
        simp only [Nat.zero_mul,Nat.add_zero] at nextChecked ⊢
        have sizes : limit-start=stride+(limit-(start+stride)) := by omega
        have accumulated : sumFromAt base raw start (limit-start)=(sumFromAt base raw start stride).add next := by
          rw [sizes,sumFromAt_split,nextChecked]
        exact accumulated.trans (edge.trans same)
      | succ i =>
        have tailFound : (next::tail)[i]?=some record := by simpa using found
        have result := recur remaining tailFound
        simpa only [Nat.succ_mul,Nat.add_assoc,Nat.add_comm stride (i*stride)] using result

theorem SharedMoments.join {raw : ℕ → ℕ} {start count tail next : ℕ}
    {first second : SharedMoments} (nextAt : start+count=next)
    (left : sumFrom raw start count=first) (right : sumFrom raw next tail=second) :
    sumFrom raw start (count+tail)=first.add second := by
  rw [sumFrom_split,left,nextAt,right]

private theorem SharedMoments.sum_fields (base : ℕ) (raw : ℕ → ℕ) (count : ℕ) :
    sumFromAt base raw 0 count =
      ⟨∑ i ∈ range count,up (raw i*scale) (base+i),
        ∑ i ∈ range count,(raw i*scale)/(base+i)^2,
        ∑ i ∈ range count,up (raw i*scale) ((base+i)^3),
        ∑ i ∈ range count,(raw i*scale)/(base+i)^4,
        rawVariation raw count⟩ := by
  induction count with
  | zero => simp [sumFromAt,rawVariation]
  | succ count ih => simp only [sumFromAt,ih,entry,add,Nat.zero_add,rawVariation,sum_range_succ]

private theorem floor_le_real (a b : ℕ) (positive : 0<b) : ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b := by
  rw [le_div_iff₀ (by exact_mod_cast positive)]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem SharedMoments.scaled_moment_bounds {base : ℕ} (positive : 0<base) (raw : ℕ → ℕ) (count power : ℕ) :
    (((∑ i ∈ range count,(raw i*scale)/(base+i)^power):ℕ):ℝ) ≤
      reciprocalMoment base count power raw*(scale:ℝ) ∧
    reciprocalMoment base count power raw*(scale:ℝ) ≤
      (((∑ i ∈ range count,up (raw i*scale) ((base+i)^power)):ℕ):ℝ) := by
  unfold reciprocalMoment
  rw [sum_mul,Nat.cast_sum,Nat.cast_sum]
  constructor <;> apply sum_le_sum <;> intro i _
  · convert floor_le_real (raw i*scale) ((base+i)^power) (by positivity) using 1
    push_cast
    ring
  · convert up_real (raw i*scale) ((base+i)^power) (by positivity) using 1
    push_cast
    ring

theorem SharedMoments.soundAt {base : ℕ} {raw : ℕ → ℕ} {count : ℕ} {record : SharedMoments}
    (nonzero : 0<base) (checked : sumFromAt base raw 0 count=record) :
    reciprocalMoment base count 1 raw ≤ (record.first:ℝ)/scale ∧
    (record.second:ℝ)/scale ≤ reciprocalMoment base count 2 raw ∧
    reciprocalMoment base count 3 raw ≤ (record.third:ℝ)/scale ∧
    (record.fourth:ℝ)/scale ≤ reciprocalMoment base count 4 raw ∧
    rawVariation raw count=record.variation := by
  rw [←checked,sum_fields]
  have positive : (0:ℝ)<scale := by norm_num [scale]
  refine ⟨(le_div_iff₀ positive).mpr ?_,(div_le_iff₀ positive).mpr ?_,
    (le_div_iff₀ positive).mpr ?_,(div_le_iff₀ positive).mpr ?_,rfl⟩
  · simpa only [pow_one] using (scaled_moment_bounds nonzero raw count 1).2
  · exact (scaled_moment_bounds nonzero raw count 2).1
  · exact (scaled_moment_bounds nonzero raw count 3).2
  · exact (scaled_moment_bounds nonzero raw count 4).1

theorem SharedMoments.sound {raw : ℕ → ℕ} {count : ℕ} {record : SharedMoments}
    (checked : sumFrom raw 0 count=record) :
    reciprocalMoment 9236 count 1 raw ≤ (record.first:ℝ)/scale ∧
    (record.second:ℝ)/scale ≤ reciprocalMoment 9236 count 2 raw ∧
    reciprocalMoment 9236 count 3 raw ≤ (record.third:ℝ)/scale ∧
    (record.fourth:ℝ)/scale ≤ reciprocalMoment 9236 count 4 raw ∧
    rawVariation raw count=record.variation :=
  soundAt (by decide) checked

#print axioms SharedMoments.join
#print axioms SharedMoments.sound
#print axioms SharedMoments.soundAt
#print axioms SharedMoments.checkSuffixes_sound

end OppermannP2.HalfTerminalQuadratic
