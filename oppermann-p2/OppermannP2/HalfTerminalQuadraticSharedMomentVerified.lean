import OppermannP2.HalfTerminalQuadraticSharedMoments
import OppermannP2.HalfTerminalQuadraticWordTree

/-! The raw shared tail proposed by the numerical sieve. -/

namespace OppermannP2.HalfTerminalQuadratic.BridgeTail

open Lean Elab Term

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

private def packedRows (bytes : ByteArray) (start count : ℕ) : ℕ :=
  (List.range (80*count)).foldl (fun word i => word + ((bytes[80*start+i]!).toNat <<< (8*i))) 0

private partial def treeExpr (bytes : ByteArray) (start count : ℕ) : Expr :=
  if count≤16 then
    mkApp (mkConst ``WordTree.packed) (mkRawNatLit (packedRows bytes start count))
  else
    let left := count/2
    mkApp3 (mkConst ``WordTree.branch) (mkRawNatLit left) (treeExpr bytes start left)
      (treeExpr bytes (start+left) (count-left))

elab "sharedBridgeRaw%" : term => do
  let some sourceDir := (System.FilePath.mk (← getFileName)).parent
    | throwError "missing shared-tail source directory"
  let bytes ← IO.FS.readBinFile (sourceDir / ".." / "data" / "terminal-packed-gap-shared-tail.bin")
  unless bytes.size=8*19800 do throwError "incorrect length of shared terminal tail"
  return treeExpr bytes 0 1980

private def words : WordTree := sharedBridgeRaw%

def raw (i : ℕ) : ℕ :=
  if i<19800 then (words.lookup (i/10) >>> (64*(i%10))) % 2^64 else 0

private theorem block0 : SharedMoments.sumFrom raw 0 1100 =
  ⟨357843264575921166079782323334642,36648250473975669006893348837,3757262508524158590482265,385608697727745641374,65147226657087⟩ := by decide +kernel

private theorem block1 : SharedMoments.sumFrom raw 1100 1100 =
  ⟨317440943603483157550910424529257,29214605349840436733746836798,2690960953643043067035742,248075826922857114219,54289018011563⟩ := by decide +kernel

private theorem block2 : SharedMoments.sumFrom raw 2200 1100 =
  ⟨285834537437740871497028882402350,23883293193939506503958852337,1997003392266878689396529,167096777420511890954,73758767705940⟩ := by decide +kernel

private theorem block3 : SharedMoments.sumFrom raw 3300 1100 =
  ⟨259710966524851068401321154944578,19871790149545861622838929078,1521386671647735448495544,116546126628655743061,78428429823293⟩ := by decide +kernel

private theorem block4 : SharedMoments.sumFrom raw 4400 1100 =
  ⟨237462501215885249097835236330095,16757657694541176822392955362,1183175849255637283414657,83580077522649111061,81329658344158⟩ := by decide +kernel

private theorem block5 : SharedMoments.sumFrom raw 5500 1100 =
  ⟨218283792428904767391432964291584,14293561170509163017242935569,936368737356827192564258,61367822732262047770,91530942899964⟩ := by decide +kernel

private theorem block6 : SharedMoments.sumFrom raw 6600 1100 =
  ⟨201668901104276094742076026530808,12317726051620233300457334652,752636562803335708912503,46004797584060232625,97546815003200⟩ := by decide +kernel

private theorem block7 : SharedMoments.sumFrom raw 7700 1100 =
  ⟨186904977289664816159875530996977,10696860295995518724427809525,612399811088167547742637,35071710195860000444,104164260836243⟩ := by decide +kernel

private theorem block8 : SharedMoments.sumFrom raw 8800 1100 =
  ⟨173606096222691343075854842855793,9347035265041177969559324627,503395804632435648424007,27118897283847977820,111969613247741⟩ := by decide +kernel

private theorem block9 : SharedMoments.sumFrom raw 9900 1100 =
  ⟨161470515995309433258075889048761,8207399936525336776676860804,417283274154557775156982,21221169408347098008,121382084514376⟩ := by decide +kernel

private theorem block10 : SharedMoments.sumFrom raw 11000 1100 =
  ⟨150202749347983242717424684974530,7230337150444794019555162930,348129297312969148192907,16765785388144627092,130680127050086⟩ := by decide +kernel

private theorem block11 : SharedMoments.sumFrom raw 12100 1100 =
  ⟨139425648117733290107495347151486,6374063999915203498251630614,291461757227812275238512,13330244123929942531,139834261937810⟩ := by decide +kernel

private theorem block12 : SharedMoments.sumFrom raw 13200 1100 =
  ⟨128813684295559879707956802613664,5607042606697915993366927830,244111683061766670089697,10629824303082354732,150541080534366⟩ := by decide +kernel

private theorem block13 : SharedMoments.sumFrom raw 14300 1100 =
  ⟨118001328642349925462273115665538,4901872158897178225225583299,203663167527121892777998,8463273915771354853,162216722075456⟩ := by decide +kernel

private theorem block14 : SharedMoments.sumFrom raw 15400 1100 =
  ⟨106417212497899843387153810932730,4227770223532129098186417084,167988599187851481640852,6676012433324080238,175776390280260⟩ := by decide +kernel

private theorem block15 : SharedMoments.sumFrom raw 16500 1100 =
  ⟨92696893723602558942479881124532,3529147599988250975309032034,134380907743760380541672,5117624013334139555,160464853043477⟩ := by decide +kernel

private theorem block16 : SharedMoments.sumFrom raw 17600 1100 =
  ⟨73299846073949678737863935164767,2679832593836270323583452345,97987320941947829219823,3583353402194922435,100582399456804⟩ := by decide +kernel

private theorem block17 : SharedMoments.sumFrom raw 18700 1100 =
  ⟨36688561440831960658655400625528,1294629172643938272683393040,45687729386649854358356,1612475343515187932,19853169213942⟩ := by decide +kernel

/-- Directed integer ticks, with common scale `10^18` for the four moments. -/
def summary : SharedMoments :=
  ⟨3245772420538638346975496253517620,217082875087489760884356786765,15905284027762656483684941,1257870496350093466704,1919495820635766⟩

theorem summary_checked : SharedMoments.sumFrom raw 0 19800=summary := by
  exact SharedMoments.join rfl
    (SharedMoments.join rfl
      (SharedMoments.join rfl
        (SharedMoments.join rfl block0 block1)
        (SharedMoments.join rfl block2 block3))
      (SharedMoments.join rfl
        (SharedMoments.join rfl block4 block5)
        (SharedMoments.join rfl
          block6
          (SharedMoments.join rfl block7 block8))))
    (SharedMoments.join rfl
      (SharedMoments.join rfl
        (SharedMoments.join rfl block9 block10)
        (SharedMoments.join rfl block11 block12))
      (SharedMoments.join rfl
        (SharedMoments.join rfl block13 block14)
        (SharedMoments.join rfl
          block15
          (SharedMoments.join rfl block16 block17))))

theorem raw_first : raw 0=3190372939184256 := by decide +kernel

theorem raw_end : raw 19800=0 := rfl

theorem moment_bounds :
    reciprocalMoment 9236 19800 1 raw ≤ (3245772420538638346975496253517620:ℝ)/10^18 ∧
    (217082875087489760884356786765:ℝ)/10^18 ≤ reciprocalMoment 9236 19800 2 raw ∧
    reciprocalMoment 9236 19800 3 raw ≤ (15905284027762656483684941:ℝ)/10^18 ∧
    (1257870496350093466704:ℝ)/10^18 ≤ reciprocalMoment 9236 19800 4 raw ∧
    rawVariation raw 19800=1919495820635766 := by
  simpa only [summary,SharedMoments.scale,Nat.cast_pow,Nat.cast_ofNat] using SharedMoments.sound summary_checked

#print axioms summary_checked
#print axioms raw_first
#print axioms raw_end
#print axioms moment_bounds

end OppermannP2.HalfTerminalQuadratic.BridgeTail
