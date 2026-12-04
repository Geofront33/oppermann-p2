import OppermannP2.HalfTerminalFiveObservedAssembly
import Through1972
import Through1974
import Through1976
import Through1978
import Through1980
import Through1982
import Through1984
import Through1986
import Through1988
import Through1990
import Through1992
import Through1994
import Through1996
import Through1998
import Through2000
import Through2002
import Through2004
import Through2006
import Through2008
import Through2010
import Through2012
import Through2014
import Through2016
import Through2018
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk2018

private noncomputable def Through1972Caps : ℕ → Limits
  | 1970 => FivePackedReplay.Through1972.caps1970
  | 1971 => FivePackedReplay.Through1972.caps1971
  | _ => ⟨0, 0⟩

private theorem Through1972Agreement (i : ℕ) (lower : 1970 ≤ i) (upper : i < 1972) :
    FivePackedReplay.Through1972.observe i = (Through1972Caps i).check := by
  have whereAt : i = 1970 ∨ i = 1971 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1972Segment : ObservedSegment Through1972Caps 1970 1972 FivePackedReplay.Through1972.initial FivePackedReplay.Through1972.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1972.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1972.replay Through1972Agreement

private noncomputable def Through1974Caps : ℕ → Limits
  | 1972 => FivePackedReplay.Through1974.caps1972
  | 1973 => FivePackedReplay.Through1974.caps1973
  | _ => ⟨0, 0⟩

private theorem Through1974Agreement (i : ℕ) (lower : 1972 ≤ i) (upper : i < 1974) :
    FivePackedReplay.Through1974.observe i = (Through1974Caps i).check := by
  have whereAt : i = 1972 ∨ i = 1973 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1974Segment : ObservedSegment Through1974Caps 1972 1974 FivePackedReplay.Through1974.initial FivePackedReplay.Through1974.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1974.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1974.replay Through1974Agreement

private noncomputable def Through1976Caps : ℕ → Limits
  | 1974 => FivePackedReplay.Through1976.caps1974
  | 1975 => FivePackedReplay.Through1976.caps1975
  | _ => ⟨0, 0⟩

private theorem Through1976Agreement (i : ℕ) (lower : 1974 ≤ i) (upper : i < 1976) :
    FivePackedReplay.Through1976.observe i = (Through1976Caps i).check := by
  have whereAt : i = 1974 ∨ i = 1975 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1976Segment : ObservedSegment Through1976Caps 1974 1976 FivePackedReplay.Through1976.initial FivePackedReplay.Through1976.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1976.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1976.replay Through1976Agreement

private noncomputable def Through1978Caps : ℕ → Limits
  | 1976 => FivePackedReplay.Through1978.caps1976
  | 1977 => FivePackedReplay.Through1978.caps1977
  | _ => ⟨0, 0⟩

private theorem Through1978Agreement (i : ℕ) (lower : 1976 ≤ i) (upper : i < 1978) :
    FivePackedReplay.Through1978.observe i = (Through1978Caps i).check := by
  have whereAt : i = 1976 ∨ i = 1977 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1978Segment : ObservedSegment Through1978Caps 1976 1978 FivePackedReplay.Through1978.initial FivePackedReplay.Through1978.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1978.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1978.replay Through1978Agreement

private noncomputable def Through1980Caps : ℕ → Limits
  | 1978 => FivePackedReplay.Through1980.caps1978
  | 1979 => FivePackedReplay.Through1980.caps1979
  | _ => ⟨0, 0⟩

private theorem Through1980Agreement (i : ℕ) (lower : 1978 ≤ i) (upper : i < 1980) :
    FivePackedReplay.Through1980.observe i = (Through1980Caps i).check := by
  have whereAt : i = 1978 ∨ i = 1979 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1980Segment : ObservedSegment Through1980Caps 1978 1980 FivePackedReplay.Through1980.initial FivePackedReplay.Through1980.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1980.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1980.replay Through1980Agreement

private noncomputable def Through1982Caps : ℕ → Limits
  | 1980 => FivePackedReplay.Through1982.caps1980
  | 1981 => FivePackedReplay.Through1982.caps1981
  | _ => ⟨0, 0⟩

private theorem Through1982Agreement (i : ℕ) (lower : 1980 ≤ i) (upper : i < 1982) :
    FivePackedReplay.Through1982.observe i = (Through1982Caps i).check := by
  have whereAt : i = 1980 ∨ i = 1981 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1982Segment : ObservedSegment Through1982Caps 1980 1982 FivePackedReplay.Through1982.initial FivePackedReplay.Through1982.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1982.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1982.replay Through1982Agreement

private noncomputable def Through1984Caps : ℕ → Limits
  | 1982 => FivePackedReplay.Through1984.caps1982
  | 1983 => FivePackedReplay.Through1984.caps1983
  | _ => ⟨0, 0⟩

private theorem Through1984Agreement (i : ℕ) (lower : 1982 ≤ i) (upper : i < 1984) :
    FivePackedReplay.Through1984.observe i = (Through1984Caps i).check := by
  have whereAt : i = 1982 ∨ i = 1983 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1984Segment : ObservedSegment Through1984Caps 1982 1984 FivePackedReplay.Through1984.initial FivePackedReplay.Through1984.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1984.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1984.replay Through1984Agreement

private noncomputable def Through1986Caps : ℕ → Limits
  | 1984 => FivePackedReplay.Through1986.caps1984
  | 1985 => FivePackedReplay.Through1986.caps1985
  | _ => ⟨0, 0⟩

private theorem Through1986Agreement (i : ℕ) (lower : 1984 ≤ i) (upper : i < 1986) :
    FivePackedReplay.Through1986.observe i = (Through1986Caps i).check := by
  have whereAt : i = 1984 ∨ i = 1985 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1986Segment : ObservedSegment Through1986Caps 1984 1986 FivePackedReplay.Through1986.initial FivePackedReplay.Through1986.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1986.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1986.replay Through1986Agreement

private noncomputable def Through1988Caps : ℕ → Limits
  | 1986 => FivePackedReplay.Through1988.caps1986
  | 1987 => FivePackedReplay.Through1988.caps1987
  | _ => ⟨0, 0⟩

private theorem Through1988Agreement (i : ℕ) (lower : 1986 ≤ i) (upper : i < 1988) :
    FivePackedReplay.Through1988.observe i = (Through1988Caps i).check := by
  have whereAt : i = 1986 ∨ i = 1987 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1988Segment : ObservedSegment Through1988Caps 1986 1988 FivePackedReplay.Through1988.initial FivePackedReplay.Through1988.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1988.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1988.replay Through1988Agreement

private noncomputable def Through1990Caps : ℕ → Limits
  | 1988 => FivePackedReplay.Through1990.caps1988
  | 1989 => FivePackedReplay.Through1990.caps1989
  | _ => ⟨0, 0⟩

private theorem Through1990Agreement (i : ℕ) (lower : 1988 ≤ i) (upper : i < 1990) :
    FivePackedReplay.Through1990.observe i = (Through1990Caps i).check := by
  have whereAt : i = 1988 ∨ i = 1989 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1990Segment : ObservedSegment Through1990Caps 1988 1990 FivePackedReplay.Through1990.initial FivePackedReplay.Through1990.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1990.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1990.replay Through1990Agreement

private noncomputable def Through1992Caps : ℕ → Limits
  | 1990 => FivePackedReplay.Through1992.caps1990
  | 1991 => FivePackedReplay.Through1992.caps1991
  | _ => ⟨0, 0⟩

private theorem Through1992Agreement (i : ℕ) (lower : 1990 ≤ i) (upper : i < 1992) :
    FivePackedReplay.Through1992.observe i = (Through1992Caps i).check := by
  have whereAt : i = 1990 ∨ i = 1991 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1992Segment : ObservedSegment Through1992Caps 1990 1992 FivePackedReplay.Through1992.initial FivePackedReplay.Through1992.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1992.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1992.replay Through1992Agreement

private noncomputable def Through1994Caps : ℕ → Limits
  | 1992 => FivePackedReplay.Through1994.caps1992
  | 1993 => FivePackedReplay.Through1994.caps1993
  | _ => ⟨0, 0⟩

private theorem Through1994Agreement (i : ℕ) (lower : 1992 ≤ i) (upper : i < 1994) :
    FivePackedReplay.Through1994.observe i = (Through1994Caps i).check := by
  have whereAt : i = 1992 ∨ i = 1993 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1994Segment : ObservedSegment Through1994Caps 1992 1994 FivePackedReplay.Through1994.initial FivePackedReplay.Through1994.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1994.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1994.replay Through1994Agreement

private noncomputable def Through1996Caps : ℕ → Limits
  | 1994 => FivePackedReplay.Through1996.caps1994
  | 1995 => FivePackedReplay.Through1996.caps1995
  | _ => ⟨0, 0⟩

private theorem Through1996Agreement (i : ℕ) (lower : 1994 ≤ i) (upper : i < 1996) :
    FivePackedReplay.Through1996.observe i = (Through1996Caps i).check := by
  have whereAt : i = 1994 ∨ i = 1995 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1996Segment : ObservedSegment Through1996Caps 1994 1996 FivePackedReplay.Through1996.initial FivePackedReplay.Through1996.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1996.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1996.replay Through1996Agreement

private noncomputable def Through1998Caps : ℕ → Limits
  | 1996 => FivePackedReplay.Through1998.caps1996
  | 1997 => FivePackedReplay.Through1998.caps1997
  | _ => ⟨0, 0⟩

private theorem Through1998Agreement (i : ℕ) (lower : 1996 ≤ i) (upper : i < 1998) :
    FivePackedReplay.Through1998.observe i = (Through1998Caps i).check := by
  have whereAt : i = 1996 ∨ i = 1997 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1998Segment : ObservedSegment Through1998Caps 1996 1998 FivePackedReplay.Through1998.initial FivePackedReplay.Through1998.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1998.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1998.replay Through1998Agreement

private noncomputable def Through2000Caps : ℕ → Limits
  | 1998 => FivePackedReplay.Through2000.caps1998
  | 1999 => FivePackedReplay.Through2000.caps1999
  | _ => ⟨0, 0⟩

private theorem Through2000Agreement (i : ℕ) (lower : 1998 ≤ i) (upper : i < 2000) :
    FivePackedReplay.Through2000.observe i = (Through2000Caps i).check := by
  have whereAt : i = 1998 ∨ i = 1999 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2000Segment : ObservedSegment Through2000Caps 1998 2000 FivePackedReplay.Through2000.initial FivePackedReplay.Through2000.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2000.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2000.replay Through2000Agreement

private noncomputable def Through2002Caps : ℕ → Limits
  | 2000 => FivePackedReplay.Through2002.caps2000
  | 2001 => FivePackedReplay.Through2002.caps2001
  | _ => ⟨0, 0⟩

private theorem Through2002Agreement (i : ℕ) (lower : 2000 ≤ i) (upper : i < 2002) :
    FivePackedReplay.Through2002.observe i = (Through2002Caps i).check := by
  have whereAt : i = 2000 ∨ i = 2001 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2002Segment : ObservedSegment Through2002Caps 2000 2002 FivePackedReplay.Through2002.initial FivePackedReplay.Through2002.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2002.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2002.replay Through2002Agreement

private noncomputable def Through2004Caps : ℕ → Limits
  | 2002 => FivePackedReplay.Through2004.caps2002
  | 2003 => FivePackedReplay.Through2004.caps2003
  | _ => ⟨0, 0⟩

private theorem Through2004Agreement (i : ℕ) (lower : 2002 ≤ i) (upper : i < 2004) :
    FivePackedReplay.Through2004.observe i = (Through2004Caps i).check := by
  have whereAt : i = 2002 ∨ i = 2003 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2004Segment : ObservedSegment Through2004Caps 2002 2004 FivePackedReplay.Through2004.initial FivePackedReplay.Through2004.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2004.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2004.replay Through2004Agreement

private noncomputable def Through2006Caps : ℕ → Limits
  | 2004 => FivePackedReplay.Through2006.caps2004
  | 2005 => FivePackedReplay.Through2006.caps2005
  | _ => ⟨0, 0⟩

private theorem Through2006Agreement (i : ℕ) (lower : 2004 ≤ i) (upper : i < 2006) :
    FivePackedReplay.Through2006.observe i = (Through2006Caps i).check := by
  have whereAt : i = 2004 ∨ i = 2005 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2006Segment : ObservedSegment Through2006Caps 2004 2006 FivePackedReplay.Through2006.initial FivePackedReplay.Through2006.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2006.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2006.replay Through2006Agreement

private noncomputable def Through2008Caps : ℕ → Limits
  | 2006 => FivePackedReplay.Through2008.caps2006
  | 2007 => FivePackedReplay.Through2008.caps2007
  | _ => ⟨0, 0⟩

private theorem Through2008Agreement (i : ℕ) (lower : 2006 ≤ i) (upper : i < 2008) :
    FivePackedReplay.Through2008.observe i = (Through2008Caps i).check := by
  have whereAt : i = 2006 ∨ i = 2007 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2008Segment : ObservedSegment Through2008Caps 2006 2008 FivePackedReplay.Through2008.initial FivePackedReplay.Through2008.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2008.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2008.replay Through2008Agreement

private noncomputable def Through2010Caps : ℕ → Limits
  | 2008 => FivePackedReplay.Through2010.caps2008
  | 2009 => FivePackedReplay.Through2010.caps2009
  | _ => ⟨0, 0⟩

private theorem Through2010Agreement (i : ℕ) (lower : 2008 ≤ i) (upper : i < 2010) :
    FivePackedReplay.Through2010.observe i = (Through2010Caps i).check := by
  have whereAt : i = 2008 ∨ i = 2009 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2010Segment : ObservedSegment Through2010Caps 2008 2010 FivePackedReplay.Through2010.initial FivePackedReplay.Through2010.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2010.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2010.replay Through2010Agreement

private noncomputable def Through2012Caps : ℕ → Limits
  | 2010 => FivePackedReplay.Through2012.caps2010
  | 2011 => FivePackedReplay.Through2012.caps2011
  | _ => ⟨0, 0⟩

private theorem Through2012Agreement (i : ℕ) (lower : 2010 ≤ i) (upper : i < 2012) :
    FivePackedReplay.Through2012.observe i = (Through2012Caps i).check := by
  have whereAt : i = 2010 ∨ i = 2011 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2012Segment : ObservedSegment Through2012Caps 2010 2012 FivePackedReplay.Through2012.initial FivePackedReplay.Through2012.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2012.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2012.replay Through2012Agreement

private noncomputable def Through2014Caps : ℕ → Limits
  | 2012 => FivePackedReplay.Through2014.caps2012
  | 2013 => FivePackedReplay.Through2014.caps2013
  | _ => ⟨0, 0⟩

private theorem Through2014Agreement (i : ℕ) (lower : 2012 ≤ i) (upper : i < 2014) :
    FivePackedReplay.Through2014.observe i = (Through2014Caps i).check := by
  have whereAt : i = 2012 ∨ i = 2013 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2014Segment : ObservedSegment Through2014Caps 2012 2014 FivePackedReplay.Through2014.initial FivePackedReplay.Through2014.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2014.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2014.replay Through2014Agreement

private noncomputable def Through2016Caps : ℕ → Limits
  | 2014 => FivePackedReplay.Through2016.caps2014
  | 2015 => FivePackedReplay.Through2016.caps2015
  | _ => ⟨0, 0⟩

private theorem Through2016Agreement (i : ℕ) (lower : 2014 ≤ i) (upper : i < 2016) :
    FivePackedReplay.Through2016.observe i = (Through2016Caps i).check := by
  have whereAt : i = 2014 ∨ i = 2015 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2016Segment : ObservedSegment Through2016Caps 2014 2016 FivePackedReplay.Through2016.initial FivePackedReplay.Through2016.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2016.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2016.replay Through2016Agreement

private noncomputable def Through2018Caps : ℕ → Limits
  | 2016 => FivePackedReplay.Through2018.caps2016
  | 2017 => FivePackedReplay.Through2018.caps2017
  | _ => ⟨0, 0⟩

private theorem Through2018Agreement (i : ℕ) (lower : 2016 ≤ i) (upper : i < 2018) :
    FivePackedReplay.Through2018.observe i = (Through2018Caps i).check := by
  have whereAt : i = 2016 ∨ i = 2017 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2018Segment : ObservedSegment Through2018Caps 2016 2018 FivePackedReplay.Through2018.initial FivePackedReplay.Through2018.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2018.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2018.replay Through2018Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 1994 (splitLimits 1982 (splitLimits 1976 (splitLimits 1972 Through1972Caps (splitLimits 1974 Through1974Caps Through1976Caps)) (splitLimits 1978 Through1978Caps (splitLimits 1980 Through1980Caps Through1982Caps))) (splitLimits 1988 (splitLimits 1984 Through1984Caps (splitLimits 1986 Through1986Caps Through1988Caps)) (splitLimits 1990 Through1990Caps (splitLimits 1992 Through1992Caps Through1994Caps)))) (splitLimits 2006 (splitLimits 2000 (splitLimits 1996 Through1996Caps (splitLimits 1998 Through1998Caps Through2000Caps)) (splitLimits 2002 Through2002Caps (splitLimits 2004 Through2004Caps Through2006Caps))) (splitLimits 2012 (splitLimits 2008 Through2008Caps (splitLimits 2010 Through2010Caps Through2012Caps)) (splitLimits 2014 Through2014Caps (splitLimits 2016 Through2016Caps Through2018Caps)))))

theorem segment : ObservedSegment limits 1970 2018
    FivePackedReplay.Through1972.initial FivePackedReplay.Through2018.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1972Segment (ObservedSegment.join Through1974Segment Through1976Segment)) (ObservedSegment.join Through1978Segment (ObservedSegment.join Through1980Segment Through1982Segment))) (ObservedSegment.join (ObservedSegment.join Through1984Segment (ObservedSegment.join Through1986Segment Through1988Segment)) (ObservedSegment.join Through1990Segment (ObservedSegment.join Through1992Segment Through1994Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1996Segment (ObservedSegment.join Through1998Segment Through2000Segment)) (ObservedSegment.join Through2002Segment (ObservedSegment.join Through2004Segment Through2006Segment))) (ObservedSegment.join (ObservedSegment.join Through2008Segment (ObservedSegment.join Through2010Segment Through2012Segment)) (ObservedSegment.join Through2014Segment (ObservedSegment.join Through2016Segment Through2018Segment)))))

end FiveObservedChunk2018
