import OnlineReachabilityPreservers.SteinerStackPrefixMove
import OnlineReachabilityPreservers.SteinerUnaryThinRoundedRowsMachine

/-! Pair supplied arc rows with their corresponding rank words, using the exact service delimiters. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinSeedPairPort := Fin 4
private abbrev ThinSeedPairSymbol := SteinerGraphSeedStartSymbol
private abbrev ThinSeedPairWord := List ThinSeedPairSymbol

private inductive ThinSeedPairLabel where
  | reverse
  | next
  | endpoint (second : Bool)
  | rank
  deriving Fintype

private abbrev ThinSeedPairState := Option ThinSeedPairSymbol
private abbrev ThinSeedPairCode := StackMachineTag.Program ThinSeedPairPort ThinSeedPairSymbol
  ThinSeedPairLabel ThinSeedPairState

private def thinSeedPairEnd : ThinSeedPairSymbol := steinerGraphSeedWordSymbol none
private def thinSeedPairBit (bit : Bool) : ThinSeedPairSymbol := steinerGraphSeedWordSymbol (some bit)
private def thinSeedPairMark : ThinSeedPairSymbol := Sum.inl ()

private def thinSeedPairMove (src dst : ThinSeedPairPort) (apart : src ≠ dst)
    (delimiter : Option ThinSeedPairSymbol) (insert : ThinSeedPairWord) (again after : ThinSeedPairLabel) :
    StackPrefixMove ThinSeedPairPort ThinSeedPairSymbol ThinSeedPairLabel ThinSeedPairState where
  source := src
  destination := dst
  apart := apart
  delimiter := delimiter
  insert := insert
  again := again
  after := some after
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def thinSeedPairReverse :=
  thinSeedPairMove 1 2 (by decide) none [] .reverse .next

private def thinSeedPairAfterEndpoint (second : Bool) : ThinSeedPairLabel :=
  if second then .rank else .endpoint true

private def thinSeedPairEndpoint (second : Bool) :=
  thinSeedPairMove 0 3 (by decide) (some thinSeedPairEnd) [thinSeedPairEnd]
    (.endpoint second) (thinSeedPairAfterEndpoint second)

private def thinSeedPairRank :=
  thinSeedPairMove 2 3 (by decide) (some thinSeedPairEnd) [thinSeedPairMark] .rank .next

private def thinSeedPairProgram : ThinSeedPairLabel → ThinSeedPairCode
  | .reverse => thinSeedPairReverse.code
  | .next => peek 0 (fun _ => id) <|
      branch Option.isSome (load (fun _ => none) (goto (fun _ => .endpoint false))) (load (fun _ => none) halt)
  | .endpoint second => (thinSeedPairEndpoint second).code
  | .rank => thinSeedPairRank.code

/-- Form a reverse archive of the exact service records from the two input queues. -/
abbrev steinerUnaryThinSeedArcPairsMachine : FinTM2 where
  K := ThinSeedPairPort
  k₀ := 0
  k₁ := 3
  Γ _ := ThinSeedPairSymbol
  Λ := ThinSeedPairLabel
  σ := ThinSeedPairState
  main := .reverse
  initialState := none
  m := thinSeedPairProgram

private abbrev ThinSeedPairHost := steinerUnaryThinSeedArcPairsMachine
private abbrev ThinSeedPairRun (first last : ThinSeedPairHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinSeedPairHost.step first (some last) time

private def thinSeedPairCfg (phase : Option ThinSeedPairLabel) (arcs stored ranks archive : ThinSeedPairWord) :
    ThinSeedPairHost.Cfg := ⟨phase,none,![arcs,stored,ranks,archive]⟩

def steinerUnaryThinSeedArcPairsStart (arcs stored archive : ThinSeedPairWord) : ThinSeedPairHost.Cfg :=
  thinSeedPairCfg (some .reverse) arcs stored [] archive

def steinerUnaryThinSeedArcPairsHalted (archive : ThinSeedPairWord) : ThinSeedPairHost.Cfg :=
  thinSeedPairCfg none [] [] [] archive

private def thinSeedPairKey (n : ℕ) : ThinSeedPairWord := List.replicate n (thinSeedPairBit true)++[thinSeedPairEnd]

private def thinSeedPairDigits (bits : List Bool) : ThinSeedPairWord := bits.map thinSeedPairBit

/-- The supplied rank queue uses one graph-word delimiter after each low-first number. -/
def encodeSteinerThinSeedArcPairWords (words : List (List Bool)) : ThinSeedPairWord :=
  words.flatMap fun bits => thinSeedPairDigits bits++[thinSeedPairEnd]

private theorem thinSeedPairArcCons {n : ℕ} (arc : Fin n × Fin n) (arcs : List (Fin n × Fin n)) :
    encodeSteinerUnaryCutRowStream (arc::arcs) =
      thinSeedPairKey arc.1.val++(thinSeedPairKey arc.2.val++encodeSteinerUnaryCutRowStream arcs) := by
  simp only [encodeSteinerUnaryCutRowStream,List.map_cons,steinerUnaryArcValues,encodeSteinerUnaryArcRows_cons,List.map_append,
    thinSeedPairKey,thinSeedPairEnd,thinSeedPairBit,List.map_replicate,List.map_cons]
  simp only [List.append_assoc,List.singleton_append]

private theorem thinSeedPairRankCons (bits : List Bool) (rows : List (List Bool)) :
    encodeSteinerThinSeedArcPairWords (bits::rows) =
      thinSeedPairDigits bits++thinSeedPairEnd::encodeSteinerThinSeedArcPairWords rows := by
  simp only [encodeSteinerThinSeedArcPairWords,List.flatMap_cons,List.append_assoc,List.singleton_append]

private theorem thinSeedPairRowRecord {n : ℕ} (row : BinaryThinThresholdRow n) :
    encodeSteinerUnaryThinRoundingSample row.arc row.sample =
      thinSeedPairKey row.arc.1.val++(thinSeedPairKey row.arc.2.val++(thinSeedPairDigits row.sample++[thinSeedPairMark])) := by
  unfold encodeSteinerUnaryThinRoundingSample
  rw [thinSeedPairArcCons]
  simp only [List.append_assoc]
  rfl

private def thinSeedPairThen {first middle last : ThinSeedPairHost.Cfg} {x y : ℕ}
    (before : ThinSeedPairRun first middle x) (after : ThinSeedPairRun middle last y) : ThinSeedPairRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private def thinSeedPairSingle {first last : ThinSeedPairHost.Cfg} (step : ThinSeedPairHost.step first = some last) :
    ThinSeedPairRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩

private def thinSeedPairUnpack (arcs ranks archive : ThinSeedPairWord) :
    ThinSeedPairRun (steinerUnaryThinSeedArcPairsStart arcs ranks.reverse archive)
      (thinSeedPairCfg (some .next) arcs [] ranks archive) (ranks.length+1) := by
  let tapes : ThinSeedPairPort → ThinSeedPairWord := ![arcs,ranks.reverse,[],archive]
  have run := thinSeedPairReverse.runAll (host := thinSeedPairProgram) rfl ranks.reverse tapes rfl rfl
  have chart : thinSeedPairReverse.afterTapes ranks.reverse [] tapes = ![arcs,[],ranks,archive] := by
    unfold StackPrefixMove.afterTapes
    change Function.update (Function.update tapes 2 ([]++ranks.reverse.reverse++tapes 2)) 1 [].tail = _
    rw [List.reverse_reverse,List.nil_append]
    change Function.update (Function.update tapes 2 (ranks++[])) 1 [] = _
    rw [List.append_nil]
    funext slot
    fin_cases slot <;> rfl
  rw [chart,List.length_reverse] at run
  exact run

private theorem thinSeedPairReverseKey (n : ℕ) :
    (thinSeedPairKey n).reverse = thinSeedPairEnd :: (List.replicate n (thinSeedPairBit true)).reverse := by
  simp only [thinSeedPairKey,List.reverse_append,List.reverse_singleton,List.singleton_append]

private def thinSeedPairMoveEndpoint (second : Bool) (n : ℕ) (rest ranks archive : ThinSeedPairWord) :
    ThinSeedPairRun (thinSeedPairCfg (some (.endpoint second)) (thinSeedPairKey n++rest) [] ranks archive)
      (thinSeedPairCfg (some (thinSeedPairAfterEndpoint second)) rest [] ranks ((thinSeedPairKey n).reverse++archive))
      (n+1) := by
  let tape := List.replicate n (thinSeedPairBit true)++thinSeedPairEnd::rest
  let chart : ThinSeedPairPort → ThinSeedPairWord := ![tape,[],ranks,archive]
  let move := thinSeedPairEndpoint second
  have run := move.runUnary (host := thinSeedPairProgram) rfl (thinSeedPairBit true) n (thinSeedPairEnd::rest)
    chart rfl rfl rfl
  have close : move.afterTapes (List.replicate n (thinSeedPairBit true)) (thinSeedPairEnd::rest) chart =
      ![rest,[],ranks,(thinSeedPairKey n).reverse++archive] := by
    rw [thinSeedPairReverseKey]
    funext slot
    fin_cases slot <;> rfl
  have begin : thinSeedPairKey n++rest=tape := by
    simp only [tape,thinSeedPairKey,List.append_assoc,List.singleton_append]
  rw [begin]
  rw [close] at run
  exact run

private def thinSeedPairMoveRank (bits : List Bool) (arcs rest archive : ThinSeedPairWord) :
    ThinSeedPairRun (thinSeedPairCfg (some .rank) arcs [] (thinSeedPairDigits bits++thinSeedPairEnd::rest) archive)
      (thinSeedPairCfg (some .next) arcs [] rest ((thinSeedPairDigits bits++[thinSeedPairMark]).reverse++archive))
      (bits.length+1) := by
  let chart : ThinSeedPairPort → ThinSeedPairWord := ![arcs,[],thinSeedPairDigits bits++thinSeedPairEnd::rest,archive]
  have allowed (v : ThinSeedPairSymbol) (mem : v ∈ thinSeedPairDigits bits) : thinSeedPairRank.accept (some v) = true := by
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
    cases b <;> rfl
  have run := thinSeedPairRank.run (host := thinSeedPairProgram) rfl (thinSeedPairDigits bits) (thinSeedPairEnd::rest)
    chart rfl allowed rfl
  have close : thinSeedPairRank.afterTapes (thinSeedPairDigits bits) (thinSeedPairEnd::rest) chart =
      ![arcs,[],rest,(thinSeedPairDigits bits++[thinSeedPairMark]).reverse++archive] := by
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append]
    funext slot
    fin_cases slot <;> rfl
  rw [close] at run
  rw [show (thinSeedPairDigits bits).length=bits.length from List.length_map _] at run
  exact run

private def thinSeedPairOpen (head : ThinSeedPairSymbol) (arcs ranks archive : ThinSeedPairWord) :
    ThinSeedPairRun (thinSeedPairCfg (some .next) (head::arcs) [] ranks archive)
      (thinSeedPairCfg (some (.endpoint false)) (head::arcs) [] ranks archive) 1 := thinSeedPairSingle rfl

private def thinSeedPairOne {n : ℕ} (row : BinaryThinThresholdRow n) (arcs ranks archive : ThinSeedPairWord) :
    let queue := thinSeedPairKey row.arc.1.val++(thinSeedPairKey row.arc.2.val++arcs)
    ThinSeedPairRun (thinSeedPairCfg (some .next) queue [] (thinSeedPairDigits row.sample++thinSeedPairEnd::ranks) archive)
      (thinSeedPairCfg (some .next) arcs [] ranks ((encodeSteinerUnaryThinRoundingSample row.arc row.sample).reverse++archive))
      (1+(row.arc.1.val+1)+(row.arc.2.val+1)+(row.sample.length+1)) := by
  intro queue
  let words := thinSeedPairDigits row.sample++thinSeedPairEnd::ranks
  have nonempty : queue ≠ [] := by
    simp [queue,thinSeedPairKey]
  have openRow : ThinSeedPairRun (thinSeedPairCfg (some .next) queue [] words archive)
      (thinSeedPairCfg (some (.endpoint false)) queue [] words archive) 1 := by
    cases shape : queue with
    | nil => exact False.elim (nonempty shape)
    | cons head rest => exact thinSeedPairOpen head rest words archive
  have left := thinSeedPairMoveEndpoint false row.arc.1.val (thinSeedPairKey row.arc.2.val++arcs) words archive
  have right := thinSeedPairMoveEndpoint true row.arc.2.val arcs words ((thinSeedPairKey row.arc.1.val).reverse++archive)
  have rank := thinSeedPairMoveRank row.sample arcs ranks
    ((thinSeedPairKey row.arc.2.val).reverse++((thinSeedPairKey row.arc.1.val).reverse++archive))
  have run := thinSeedPairThen (thinSeedPairThen (thinSeedPairThen openRow left) right) rank
  rw [thinSeedPairRowRecord,List.reverse_append,List.reverse_append,List.append_assoc,List.append_assoc]
  exact run

private def thinSeedPairLoop {n : ℕ} (rows : List (BinaryThinThresholdRow n)) (archive : ThinSeedPairWord) :
    let keys := encodeSteinerUnaryCutRowStream (rows.map BinaryThinThresholdRow.arc)
    let ranks := encodeSteinerThinSeedArcPairWords (rows.map BinaryThinThresholdRow.sample)
    ThinSeedPairRun (thinSeedPairCfg (some .next) keys [] ranks archive)
      (steinerUnaryThinSeedArcPairsHalted ((encodeSteinerUnaryThinRoundingSampleStream rows).reverse++archive))
      (rows.length+keys.length+ranks.length+1) := by
  induction rows generalizing archive with
  | nil =>
    exact thinSeedPairSingle rfl
  | cons row rest ih =>
    let keys := encodeSteinerUnaryCutRowStream (rest.map BinaryThinThresholdRow.arc)
    let ranks := encodeSteinerThinSeedArcPairWords (rest.map BinaryThinThresholdRow.sample)
    have one := thinSeedPairOne row keys ranks archive
    have more := ih ((encodeSteinerUnaryThinRoundingSample row.arc row.sample).reverse++archive)
    have run := thinSeedPairThen one more
    have hKey : (encodeSteinerUnaryCutRowStream ((row::rest).map BinaryThinThresholdRow.arc)) =
        thinSeedPairKey row.arc.1.val++(thinSeedPairKey row.arc.2.val++keys) := thinSeedPairArcCons _ _
    have hRank : encodeSteinerThinSeedArcPairWords ((row::rest).map BinaryThinThresholdRow.sample) =
        thinSeedPairDigits row.sample++thinSeedPairEnd::ranks := thinSeedPairRankCons _ _
    have result : ((encodeSteinerUnaryThinRoundingSampleStream (row::rest)).reverse++archive) =
        (encodeSteinerUnaryThinRoundingSampleStream rest).reverse++
          ((encodeSteinerUnaryThinRoundingSample row.arc row.sample).reverse++archive) := by
      simp only [encodeSteinerUnaryThinRoundingSampleStream,List.flatMap_cons,List.reverse_append,List.append_assoc]
    dsimp only
    rw [hKey,hRank,result]
    convert run using 1
    simp only [List.length_append,List.length_cons,List.length_map,thinSeedPairKey,List.length_replicate,
      List.length_nil,thinSeedPairDigits,keys,ranks]
    omega

/-- Pair every arc with its supplied rank word, returning the exact reversed service archive. -/
def steinerUnaryThinSeedArcPairsMachine_run {n : ℕ} (rows : List (BinaryThinThresholdRow n)) (archive : ThinSeedPairWord) :
    let keys := encodeSteinerUnaryCutRowStream (rows.map BinaryThinThresholdRow.arc)
    let ranks := encodeSteinerThinSeedArcPairWords (rows.map BinaryThinThresholdRow.sample)
    ThinSeedPairRun (steinerUnaryThinSeedArcPairsStart keys ranks.reverse archive)
      (steinerUnaryThinSeedArcPairsHalted ((encodeSteinerUnaryThinRoundingSampleStream rows).reverse++archive))
      (rows.length+keys.length+2*ranks.length+2) := by
  intro keys ranks
  have first := thinSeedPairUnpack keys ranks archive
  have rest := thinSeedPairLoop rows archive
  have run := thinSeedPairThen first rest
  change ThinSeedPairRun _ _ ((ranks.length+1)+(rows.length+keys.length+ranks.length+1)) at run
  rw [show (ranks.length+1)+(rows.length+keys.length+ranks.length+1) =
    rows.length+keys.length+2*ranks.length+2 by omega] at run
  exact run

private theorem thinSeedPairKeyLength {n : ℕ} (arcs : List (Fin n × Fin n)) :
    (encodeSteinerUnaryCutRowStream arcs).length≤2*n*arcs.length := by
  induction arcs with
  | nil => exact le_rfl
  | cons arc rest ih =>
    have left := arc.1.isLt
    have right := arc.2.isLt
    simp only [thinSeedPairArcCons,thinSeedPairKey,List.length_append,List.length_replicate,List.length_cons,
      List.length_nil,Nat.mul_succ]
    omega

private theorem thinSeedPairWordLength (rows : List (List Bool)) (width : ℕ)
    (bounded : ∀ bits ∈ rows, bits.length≤width) :
    (encodeSteinerThinSeedArcPairWords rows).length≤(width+1)*rows.length := by
  induction rows with
  | nil => exact le_rfl
  | cons bits rest ih =>
    have first := bounded bits List.mem_cons_self
    have later := ih (fun word member => bounded word (List.mem_cons_of_mem bits member))
    simp only [thinSeedPairRankCons,thinSeedPairDigits,List.length_append,List.length_map,List.length_cons,Nat.mul_succ]
    omega

/-- The pairing time is linear in the number of arcs at bounded endpoint and rank widths. -/
def steinerUnaryThinSeedArcPairsMachine_bounded {n : ℕ} (rows : List (BinaryThinThresholdRow n))
    (width : ℕ) (bounded : ∀ row ∈ rows, row.sample.length≤width) (archive : ThinSeedPairWord) :
    let keys := encodeSteinerUnaryCutRowStream (rows.map BinaryThinThresholdRow.arc)
    let ranks := encodeSteinerThinSeedArcPairWords (rows.map BinaryThinThresholdRow.sample)
    ThinSeedPairRun (steinerUnaryThinSeedArcPairsStart keys ranks.reverse archive)
      (steinerUnaryThinSeedArcPairsHalted ((encodeSteinerUnaryThinRoundingSampleStream rows).reverse++archive))
      ((2*n+2*width+3)*rows.length+2) := by
  intro keys ranks
  have keyBound := thinSeedPairKeyLength (rows.map BinaryThinThresholdRow.arc)
  have rankBound := thinSeedPairWordLength (rows.map BinaryThinThresholdRow.sample) width (by
    intro bits present
    obtain ⟨row,inRows,rfl⟩ := List.mem_map.mp present
    exact bounded row inRows)
  rw [List.length_map] at keyBound rankBound
  change keys.length≤2*n*rows.length at keyBound
  change ranks.length≤(width+1)*rows.length at rankBound
  have run := steinerUnaryThinSeedArcPairsMachine_run rows archive
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  calc
    rows.length+keys.length+2*ranks.length+2 ≤ rows.length+(2*n)*rows.length+2*((width+1)*rows.length)+2 := by omega
    _ = (2*n+2*width+3)*rows.length+2 := by ring

end OnlineReachabilityPreservers
