import OppermannP2.Analytic.AdaptiveD9IndexedPrice
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.ReadoutDecisions

namespace OppermannP2.AdaptiveD9CompactBand1968Through1972

open AdaptiveD9CompactPairBanks (bandPrice choiceKey indexedPrice bandPrice_eq_indexedPrice)
open AdaptiveD9CompactPhysical (boxWord)

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

private theorem choice_size : choiceData.size=607 := by decide +kernel

private theorem choices_list : choices=choiceData.toList := by
  apply List.ext_getElem
  · simp [choices,choice_size]
  · intro i hleft hright
    have bound : i<choiceData.size := by simpa using hright
    simp only [choices,List.getElem_map,List.getElem_finRange,Array.getElem_toList]
    exact getElem!_pos choiceData i bound

private theorem choices_unique : (choices.map choiceKey).Nodup := by
  rw [choices_list]
  have chain : (choiceData.toList.map (fun b => 65536*b.p+b.q)).IsChain (· < ·) := by decide +kernel
  apply List.Nodup.of_map (fun b => 65536*b.1+b.2)
  rw [List.map_map]
  exact (List.sortedLT_iff_isChain.mpr chain).nodup

private theorem choice_at_mem {slot : ℕ} (inside : slot<607) : choiceData[slot]! ∈ choices := by
  unfold choices
  exact List.mem_map.mpr ⟨⟨slot,inside⟩,by simp,rfl⟩

def pairSlots : Array ℕ := #[607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,607,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,607,607,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,607,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,607,607,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,607,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,607,607,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,607,373,374,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,402,403,404,405,406,407,408,409,410,411,607,607,412,413,414,415,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,607,607,447,448,449,450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469,470,471,472,473,474,475,476,477,478,607,607,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,607,607,507,508,509,510,511,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,531,607,607,532,533,534,535,536,537,538,539,540,541,542,543,544,545,546,547,548,549,550,551,552,607,607,553,554,555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,607,607,571,572,573,574,575,576,577,578,579,580,581,582,583,584,607,585,586,587,588,589,590,591,592,593,594,595,607,596,597,598,599,600,601,602,607,603,604,605,606,607]

def IndexedPairCondition (k : Fin 4) (idx : ℕ) : Prop :=
  let b := boxKeys[idx]!
  let bill := pairPay k idx
  if bill.1=0 then True
  else if bill.2 then
    let slot := pairSlots[idx]!
    slot < 607 ∧ (choiceKey choiceData[slot]! == b) = true ∧
      bill.1 ≤ indexedPrice 192 (localHeight k) (localHeight k+1) (trim k) choiceData[slot]!
  else bill.1 ≤ boxWord (tables k) (K k) 192 (localHeight k+1) (trim k) b

instance (k : Fin 4) (idx : ℕ) : Decidable (IndexedPairCondition k idx) := by
  unfold IndexedPairCondition
  infer_instance

attribute [local irreducible] pairSlots choiceData tables boxKeys choices pairPay

theorem indexedPair_checked (k : Fin 4) (idx : ℕ) (checked : IndexedPairCondition k idx) :
    PairWordCondition k idx := by
  unfold IndexedPairCondition at checked
  unfold PairWordCondition
  dsimp only at checked ⊢
  by_cases noCredit : (pairPay k idx).1=0
  · simp only [ite_eq_left noCredit]
  · by_cases analytic : (pairPay k idx).2=true
    · simp only [ite_eq_right noCredit,ite_eq_left analytic] at checked ⊢
      obtain ⟨inside,key,paid⟩ := checked
      have located := beq_iff_eq.mp key
      rw [←located,bandPrice_eq_indexedPrice _ _ _ _ choices_unique (choice_at_mem inside)]
      exact paid
    · simpa only [ite_eq_right noCredit,ite_eq_right analytic] using checked

#print axioms indexedPair_checked

end
end OppermannP2.AdaptiveD9CompactBand1968Through1972
