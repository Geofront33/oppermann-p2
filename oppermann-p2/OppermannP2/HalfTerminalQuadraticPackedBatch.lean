import Mathlib.Data.Nat.Pairing
import OppermannP2.HalfTerminalQuadraticPackedReadout

/-! One checked cap per distinct stage, address and span. -/

namespace OppermannP2.HalfTerminalQuadratic

set_option Elab.async false

structure ReadKey where
  stage : ℕ
  address : ℕ
  span : ℕ
  deriving DecidableEq

def ReadKey.code (key : ReadKey) : ℕ := Nat.pair key.stage (Nat.pair key.address key.span)

def ReadKey.raw (words : ℕ → TerminalWords) (key : ReadKey) : ℤ :=
  rawOffer (words key.stage) key.address key.span

structure ReadBlock where
  key : ReadKey
  cap : ℕ
  requests : List ReadRequest

def ReadBlock.check (raw : ReadKey → ℤ) (block : ReadBlock) : Bool :=
  decide (raw block.key ≤ (block.cap:ℤ)) &&
    block.requests.all fun r =>
      decide (472 < r.hi ∧ r.address=block.key.address ∧ r.span=block.key.span ∧ block.cap≤r.cap)

def orderedCodes : List ℕ → Bool
  | a :: b :: tail => decide (a < b) && orderedCodes (b :: tail)
  | _ => true

private theorem orderedCodes_sound {codes : List ℕ} (checked : orderedCodes codes=true) :
    codes.IsChain (· < ·) := by
  induction codes with
  | nil => simp
  | cons a tail ih =>
    cases tail with
    | nil => simp
    | cons b rest =>
      rw [orderedCodes,Bool.and_eq_true,decide_eq_true_eq] at checked
      exact List.isChain_cons_cons.mpr ⟨checked.1,ih checked.2⟩

def checkReadBatch (raw : ReadKey → ℤ) (batch : List ReadBlock) : Bool :=
  orderedCodes (batch.map (ReadKey.code ∘ ReadBlock.key)) && batch.all (ReadBlock.check raw)

theorem checkReadBatch_sound {raw : ReadKey → ℤ} {batch : List ReadBlock} {words : ℕ → TerminalWords}
    (checked : checkReadBatch raw batch=true)
    (faithful : ∀ block∈batch,ReadKey.raw words block.key ≤ raw block.key) :
    (batch.map ReadBlock.key).Nodup ∧
      ∀ block∈batch, ∀ r∈block.requests,
        roundedOffer (words block.key.stage) r.lo r.hi r.score r.offset ≤ r.fee := by
  rw [checkReadBatch,Bool.and_eq_true,List.all_eq_true] at checked
  constructor
  · have chain := orderedCodes_sound checked.1
    have ordered := List.isChain_iff_pairwise.mp chain
    rw [List.pairwise_map] at ordered
    change (batch.map ReadBlock.key).Pairwise (· ≠ ·)
    rw [List.pairwise_map]
    exact ordered.imp fun h eq => (ne_of_lt h) (congrArg ReadKey.code eq)
  · intro block included r requested
    have valid := checked.2 block included
    rw [ReadBlock.check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at valid
    obtain ⟨height,address,span,cap⟩ := of_decide_eq_true (valid.2 r requested)
    apply (r.rounded_le_iff _ height).2
    rw [address,span]
    have sound := (faithful block included).trans valid.1
    unfold ReadKey.raw at sound
    exact (by omega : (rawOffer (words block.key.stage) block.key.address block.key.span).toNat ≤ block.cap).trans cap

structure ReadDemand where
  stage : ℕ
  query : ReadRequest
  deriving DecidableEq

structure ReadRoute where
  block : ℕ
  request : ℕ

def ReadRoute.lookup (batch : Array ReadBlock) (route : ReadRoute) : Option ReadDemand := do
  let block ← batch[route.block]?
  let query ← block.requests[route.request]?
  return ⟨block.key.stage,query⟩

private theorem ReadRoute.lookup_sound {batch : Array ReadBlock} {route : ReadRoute} {demand : ReadDemand}
    (matchFound : route.lookup batch=some demand) :
    ∃ block∈batch.toList,demand.stage=block.key.stage ∧ demand.query∈block.requests := by
  simp only [ReadRoute.lookup,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at matchFound
  obtain ⟨block,foundBlock,query,foundQuery,rfl⟩ := matchFound
  exact ⟨block,Array.mem_toList_iff.mpr (Array.mem_of_getElem? foundBlock),rfl,List.mem_of_getElem? foundQuery⟩

def checkReadRouting (batch : Array ReadBlock) : List ReadDemand → List ReadRoute → Bool
  | [], [] => true
  | need :: needs, route :: routes => decide (route.lookup batch=some need) && checkReadRouting batch needs routes
  | _, _ => false

private theorem checkReadRouting_sound {batch : Array ReadBlock} {required : List ReadDemand} {routes : List ReadRoute}
    (checked : checkReadRouting batch required routes=true) :
    ∀ demand∈required, ∃ block∈batch.toList,demand.stage=block.key.stage ∧ demand.query∈block.requests := by
  induction required generalizing routes with
  | nil => simp
  | cons first rest ih =>
    cases routes with
    | nil => contradiction
    | cons route tail =>
      rw [checkReadRouting,Bool.and_eq_true,decide_eq_true_eq] at checked
      intro demand need
      rcases List.mem_cons.mp need with rfl | later
      · exact ReadRoute.lookup_sound checked.1
      · exact ih checked.2 demand later

def checkCoveredReadBatch (raw : ReadKey → ℤ) (batch : Array ReadBlock)
    (required : List ReadDemand) (routes : List ReadRoute) : Bool :=
  checkReadBatch raw batch.toList && checkReadRouting batch required routes

/-- A complete requested catalogue is accounted for by indexed references to the deduplicated caps. -/
theorem checkCoveredReadBatch_sound {raw : ReadKey → ℤ} {batch : Array ReadBlock} {words : ℕ → TerminalWords}
    {required : List ReadDemand} {routes : List ReadRoute}
    (checked : checkCoveredReadBatch raw batch required routes=true)
    (faithful : ∀ block∈batch.toList,ReadKey.raw words block.key ≤ raw block.key) :
    (batch.toList.map ReadBlock.key).Nodup ∧ ∀ demand∈required,
      roundedOffer (words demand.stage) demand.query.lo demand.query.hi demand.query.score
        demand.query.offset ≤ demand.query.fee := by
  rw [checkCoveredReadBatch,Bool.and_eq_true] at checked
  obtain ⟨distinct,quotes⟩ := checkReadBatch_sound checked.1 faithful
  refine ⟨distinct,?_⟩
  intro demand member
  obtain ⟨block,included,sameStage,query⟩ := checkReadRouting_sound checked.2 demand member
  rw [sameStage]
  exact quotes block included demand.query query

#print axioms checkReadBatch_sound
#print axioms checkCoveredReadBatch_sound

end OppermannP2.HalfTerminalQuadratic
