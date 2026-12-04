import OppermannP2.HalfTerminalQuadraticPackedObservation
import Batteries.Tactic.OpenPrivate

/-! An observation can be checked on just the addresses it reads. -/

namespace OppermannP2.HalfTerminalQuadratic

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.FiniteSieve.SimdWords
open LegendreP2.Joint.Packed (view)
open private low_digits from LegendreP2.SimdWords

set_option Elab.async false

def windowWord (first count word : ℕ) : ℕ := (drop word first) % radix^count

theorem windowWord_digit (first count word : ℕ) {i : ℕ} (live : i < count) :
    digit (windowWord first count word) i=digit word (first+i) := by
  unfold windowWord
  rw [low_digits live,digit_drop]

theorem windowWord_view (first count word : ℕ) {i : ℕ} (live : i < count) :
    view (windowWord first count word) i=view word (first+i) :=
  congrArg (fun a : ℕ => (a:ℤ)-LegendreP2.Joint.Packed.bias) (windowWord_digit first count word live)

def PackedStage.observationWindow (packed : PackedStage) (first count : ℕ) : PackedStage :=
  let save (p : Pair) : Pair := ⟨windowWord first count p.a,windowWord first count p.b⟩
  ⟨save packed.hard,save packed.mark0,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩

theorem PackedStage.observationWindow_raw (packed : PackedStage) (first count span : ℕ)
    {i : ℕ} (live : i < count) :
    rawOffer (packed.observationWindow first count).read (2*i) span =
      rawOffer packed.read (2*(first+i)) span := by
  have lane : 2*i/2=i := by omega
  have absolute : 2*(first+i)/2=first+i := by omega
  simp only [rawOffer,PackedStage.read,PackedStage.word,PackedStage.channel,
    ite_true,PackedStage.observationWindow,lane,absolute,windowWord_view _ _ _ live,windowWord_digit _ _ _ live]

def PackedStage.checkSpanWindow (count coordinate : ℕ) (packed : PackedStage)
    (first span caps : ℕ) : Option Bool :=
  (packed.observationWindow first count).checkSpan count coordinate span caps

theorem PackedStage.checkSpanWindow_sound {first count coordinate span caps i : ℕ} {packed : PackedStage}
    (size : count ≤ 34176) (live : i < count) (coord : view coordinate i=i)
    (checked : packed.checkSpanWindow count coordinate first span caps=some true) :
    rawOffer packed.read (2*(first+i)) span ≤ view caps i := by
  rw [←observationWindow_raw packed first count span live]
  exact checkSpan_sound size live coord checked

/-- Read one packed word per physical address, including both parities. -/
def PackedStage.unitRead (packed : PackedStage) : TerminalWords :=
  ⟨⟨fun s => digit packed.hard.a s,fun s => -(digit packed.hard.b s:ℤ)⟩,
    fun m s up => view (packed.word m up) s⟩

theorem PackedStage.unitRead_raw (packed : PackedStage) (address span : ℕ) :
    rawOffer packed.unitRead address span=rawOffer packed.read (2*address) span := by
  simp only [rawOffer,PackedStage.unitRead,PackedStage.read,show 2*address/2=address by omega]

/-- The packed comparison also checks a contiguous window on the unit address axis. -/
theorem PackedStage.checkUnitWindow_sound {first count coordinate span caps i : ℕ} {packed : PackedStage}
    (size : count≤34176) (live : i<count) (coord : view coordinate i=i)
    (checked : packed.checkSpanWindow count coordinate first span caps=some true) :
    rawOffer packed.unitRead (first+i) span≤view caps i := by
  rw [unitRead_raw]
  exact checkSpanWindow_sound size live coord checked

#print axioms PackedStage.checkSpanWindow_sound
#print axioms PackedStage.checkUnitWindow_sound

end OppermannP2.HalfTerminalQuadratic
