import OppermannP2.HalfTerminalQuadraticSharedMomentVerified
import OppermannP2.HalfTerminalQuadraticSharedTail

/-! Directed two-panel receipt for the final row of the compressed bridge. -/

namespace OppermannP2.HalfTerminalQuadratic.CompressedTail

open Lean Elab Term Finset LegendreP2.Elementary
open private treeExpr from OppermannP2.HalfTerminalQuadraticSharedMomentVerified

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

elab "compressedTailRows%" : term => do
  let some sourceDir := (System.FilePath.mk (← getFileName)).parent
    | throwError "missing compressed-tail source directory"
  let bytes ← IO.FS.readBinFile (sourceDir / ".." / "data/handoff-2026-12-03/quadratic/bridge-to-d9/shared-compressed-tail.bin")
  unless bytes.size=8*22503 do throwError "incorrect compressed tail length"
  return treeExpr (bytes ++ ByteArray.mk (Array.replicate 56 0)) 0 2251

private def words : WordTree := compressedTailRows%

def raw (i : ℕ) : ℕ :=
  if i<22503 then (words.lookup (i/10) >>> (64*(i%10))) % 2^64 else 0

private theorem leftBlock0 : SharedMoments.sumFromAt 6533 raw 0 900 =
  ⟨418724463618944877108397662749493,60145269146944040029766220904,8651211817520748156602276,1246100637403656921859,5208274870598⟩ := by decide +kernel

private theorem leftBlock1 : SharedMoments.sumFromAt 6533 raw 900 900 =
  ⟨367359413025839957520676690972255,46708086440458100012284446897,5945185473853115778010573,757548114346073155489,31769065083507⟩ := by decide +kernel

private theorem leftBlock2 : SharedMoments.sumFromAt 6533 raw 1800 900 =
  ⟨328028051844317985846144421585097,37417332979967104598667186464,4271841533920971215315979,488132002364813837180,31676176646160⟩ := by decide +kernel

private theorem leftBlock3 : SharedMoments.sumFromAt 6533 raw 2700 767 =
  ⟨253995959414362999370819604670837,26442745292120362562245964394,2754334443955866932087002,287049618448945078618,26870861017396⟩ := by decide +kernel

private def leftWords : SharedMoments := ⟨1368107887903465819846038379977682,170713433859489607202963818659,21622573269250702082015830,2778830372563488993146,95524377617661⟩

private theorem leftChecked : SharedMoments.sumFromAt 6533 raw 0 3467=leftWords :=
  (SharedMoments.joinAt rfl (SharedMoments.joinAt rfl leftBlock0 leftBlock1) (SharedMoments.joinAt rfl leftBlock2 leftBlock3))

private theorem rightBlock0 : SharedMoments.sumFromAt 6533 raw 3467 900 =
  ⟨272017408238512978755025287129360,26066813532058583104699939541,2499468859360419480292138,239814652444319920150,20561424435484⟩ := by decide +kernel

private theorem rightBlock1 : SharedMoments.sumFromAt 6533 raw 4367 900 =
  ⟨247951144093714078357752760020353,21870668057840267277531887221,1930126170024684640477648,170426388660671695838,23532578722771⟩ := by decide +kernel

private theorem rightBlock2 : SharedMoments.sumFromAt 6533 raw 5267 900 =
  ⟨228305726562841388248697068215815,18655477510052763518350946487,1525075697050488498338214,124730231771750639420,21557347499323⟩ := by decide +kernel

private theorem rightBlock3 : SharedMoments.sumFromAt 6533 raw 6167 900 =
  ⟨211272336843672329112170258042065,16080126956792581919407092429,1224350948868588396744293,93259236479281940039,15501377402743⟩ := by decide +kernel

private theorem rightBlock4 : SharedMoments.sumFromAt 6533 raw 7067 900 =
  ⟨196343037004954164176052316853464,13985212437801743547454383867,996485972918948260503376,71026722009785440004,15180150248333⟩ := by decide +kernel

private theorem rightBlock5 : SharedMoments.sumFromAt 6533 raw 7967 900 =
  ⟨183049311112885249609654934466973,12252354907931945423554874354,820355797044287158416922,54943468340208709455,7663737014885⟩ := by decide +kernel

private theorem rightBlock6 : SharedMoments.sumFromAt 6533 raw 8867 900 =
  ⟨171359274590791720440793976621858,10817869137166977165844223303,683113012825659160974558,43147939196784306406,6706106137224⟩ := by decide +kernel

private theorem rightBlock7 : SharedMoments.sumFromAt 6533 raw 9767 900 =
  ⟨160805235233938481807614808440510,9605599089146287978771358426,573922490060295748944853,34299397787544835636,5287216888430⟩ := by decide +kernel

private theorem rightBlock8 : SharedMoments.sumFromAt 6533 raw 10667 900 =
  ⟨151187028502098526634556876622783,8570154301478507185903024313,485911160718893810602687,27556191175868919220,3481476135802⟩ := by decide +kernel

private theorem rightBlock9 : SharedMoments.sumFromAt 6533 raw 11567 900 =
  ⟨142342507672743480561718358931694,7677017264765593312981321979,414128986673198378001698,22344153959598108276,1116720195148⟩ := by decide +kernel

private theorem rightBlock10 : SharedMoments.sumFromAt 6533 raw 12467 900 =
  ⟨134139151696850286394759728023800,6899593750282272531518372680,354951475680607393464035,18263832849400690808,0⟩ := by decide +kernel

private theorem rightBlock11 : SharedMoments.sumFromAt 6533 raw 13367 900 =
  ⟨126454890067195847525526311289078,6216519815010862693650096410,305653806633517251021168,15030833455255872152,0⟩ := by decide +kernel

private theorem rightBlock12 : SharedMoments.sumFromAt 6533 raw 14267 900 =
  ⟨119119474576038209164564533366900,5607791152027607796900245536,264037621076735498364249,12433823181012905703,0⟩ := by decide +kernel

private theorem rightBlock13 : SharedMoments.sumFromAt 6533 raw 15167 900 =
  ⟨111971896341743270088887898351987,5057060217996222530493097608,228426750095088789996227,10319425513600365521,0⟩ := by decide +kernel

private theorem rightBlock14 : SharedMoments.sumFromAt 6533 raw 16067 900 =
  ⟨104871211399777943413408307090189,4551409195582617960914489707,197556190889312398181249,8576114085294971185,0⟩ := by decide +kernel

private theorem rightBlock15 : SharedMoments.sumFromAt 6533 raw 16967 900 =
  ⟨97656067013611388102742404927518,4079024406070008628904714182,170397988000222276935151,7119076952683350678,0⟩ := by decide +kernel

private theorem rightBlock16 : SharedMoments.sumFromAt 6533 raw 17867 900 =
  ⟨90064943237654168665182450739855,3625767931806292773272161966,145979430315632681364202,5878015737053511999,0⟩ := by decide +kernel

private theorem rightBlock17 : SharedMoments.sumFromAt 6533 raw 18767 900 =
  ⟨81712260461363244113961690589171,3174698724404336265364531932,123356473069269999524005,4793640756264863418,0⟩ := by decide +kernel

private theorem rightBlock18 : SharedMoments.sumFromAt 6533 raw 19667 900 =
  ⟨71347064275824412019705384760546,2678753124744164425063950323,100584341255383073006006,3777192672655769824,0⟩ := by decide +kernel

private theorem rightBlock19 : SharedMoments.sumFromAt 6533 raw 20567 900 =
  ⟨57088604264226223751975993233497,2074066663511776893285291699,75358835854525805010172,2738317465061013178,0⟩ := by decide +kernel

private theorem rightBlock20 : SharedMoments.sumFromAt 6533 raw 21467 900 =
  ⟨32306626998255462993024743743479,1139051143430268537652927723,40162965143889537271118,1416247500368568806,0⟩ := by decide +kernel

private theorem rightBlock21 : SharedMoments.sumFromAt 6533 raw 22367 136 =
  ⟨906031969136482961669526739504,31300154019381582816626230,1081309394362612475413,37355454624232535,0⟩ := by decide +kernel

private def rightWords : SharedMoments := ⟨2992271232157829336899445618200399,190716329473921063054335557916,13160486282954010849909382,971932257449090630251,120588134680143⟩

private theorem rightChecked : SharedMoments.sumFromAt 6533 raw 3467 19036=rightWords :=
  (SharedMoments.joinAt rfl (SharedMoments.joinAt rfl (SharedMoments.joinAt rfl (SharedMoments.joinAt rfl rightBlock0 rightBlock1) (SharedMoments.joinAt rfl rightBlock2 (SharedMoments.joinAt rfl rightBlock3 rightBlock4))) (SharedMoments.joinAt rfl (SharedMoments.joinAt rfl rightBlock5 (SharedMoments.joinAt rfl rightBlock6 rightBlock7)) (SharedMoments.joinAt rfl rightBlock8 (SharedMoments.joinAt rfl rightBlock9 rightBlock10)))) (SharedMoments.joinAt rfl (SharedMoments.joinAt rfl (SharedMoments.joinAt rfl rightBlock11 rightBlock12) (SharedMoments.joinAt rfl rightBlock13 (SharedMoments.joinAt rfl rightBlock14 rightBlock15))) (SharedMoments.joinAt rfl (SharedMoments.joinAt rfl rightBlock16 (SharedMoments.joinAt rfl rightBlock17 rightBlock18)) (SharedMoments.joinAt rfl rightBlock19 (SharedMoments.joinAt rfl rightBlock20 rightBlock21)))))

private theorem rawFirst : raw 0=3272285135207628 := by decide +kernel

private theorem rawLast : raw 22503=0 := by decide +kernel

private theorem rightReindexed :
    SharedMoments.sumFromAt 10000 (fun j => raw (3467+j)) 0 19036=rightWords := by
  rw [←show 6533+3467=10000 by decide,←SharedMoments.sumFromAt_shift]
  exact rightChecked

theorem final_row_tail_debit :
    (∑ j ∈ range 22503,centeredFee (8193+j) (up (raw j) 30696) (up (raw (j+1)) 30696))
      ≤ 125164521894 := by
  have momentBoundsLeft := SharedMoments.soundAt (by decide) leftChecked
  have momentBoundsRight := SharedMoments.soundAt (by decide) rightReindexed
  have left := reciprocal_sum_le_moments (base:=6533) (count:=3467) (d:=1660) raw
    (by decide) momentBoundsLeft.1 momentBoundsLeft.2.1 momentBoundsLeft.2.2.1 momentBoundsLeft.2.2.2.1
  have right := reciprocal_sum_le_moments (base:=10000) (count:=19036) (d:=1660) (fun j => raw (3467+j))
    (by decide) momentBoundsRight.1 momentBoundsRight.2.1 momentBoundsRight.2.2.1 momentBoundsRight.2.2.2.1
  have principal := reciprocal_sum_le_two_panels (base:=6533) (left:=3467) (right:=19036) (d:=1660)
    raw left right
  have bound := centered_tail_le_of_principal (base:=6533) (count:=22503) (d:=1660)
    (Y:=30696) (ticks:=21100500) raw (by decide) (by decide) rawLast
    (fun j live => by
      have fit := mem_range.mp live
      exact compressed_tail_ticks (by omega) (by omega)) principal
  have variation : rawVariation raw 22503=leftWords.variation+rightWords.variation := by
    have split := rawVariation_split raw 3467 19036
    rw [momentBoundsLeft.2.2.2.2,momentBoundsRight.2.2.2.2] at split
    exact split
  refine Nat.cast_le.mp (bound.trans ?_)
  rw [variation,rawFirst]
  norm_num [leftWords,rightWords,reciprocalMomentEnvelope,SharedMoments.scale,centeredPrecision]

#print axioms final_row_tail_debit

end OppermannP2.HalfTerminalQuadratic.CompressedTail
