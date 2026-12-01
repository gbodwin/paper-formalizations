import OnlineReachabilityPreservers.SteinerUnaryThinQueueStepMachine

/-! Follow the chronological thin requests with the same live table at each reveal boundary. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing

private abbrev ThinQueueTraceHost := steinerUnaryThinQueueStepMachine
private abbrev ThinQueueTraceFields := SteinerThinTraceField → List SteinerGraphSeedStartSymbol
private abbrev ThinQueueTraceWord := List SteinerThinTraceSymbol
private abbrev ThinQueueTraceRun (first last : ThinQueueTraceHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinQueueTraceHost.step first (some last) time

private def thinQueueTraceThen {first middle last : ThinQueueTraceHost.Cfg} {x y : ℕ}
    (before : ThinQueueTraceRun first middle x) (after : ThinQueueTraceRun middle last y) : ThinQueueTraceRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem thinQueueTraceEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y order
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left order _))

private def thinQueueTracePackets {n : ℕ} (arcs keys : List (Fin n × Fin n)) (ceiling factor : List Bool)
    (samples : List (BinaryThinThresholdRow n)) (requests : List (Fin n × Fin n)) (supply : ℕ) : ThinQueueTraceWord :=
  requests.flatMap fun demand =>
    steinerUnaryThinPacketWriterAnswer (steinerThinTraceFieldWords arcs keys ceiling factor samples demand supply)

private theorem thinQueueTracePackets_count {n : ℕ} (arcs keys : List (Fin n × Fin n)) (ceiling factor : List Bool)
    (samples : List (BinaryThinThresholdRow n)) (requests : List (Fin n × Fin n)) (supply : ℕ) :
    requests.length≤(thinQueueTracePackets arcs keys ceiling factor samples requests supply).length := by
  induction requests with
  | nil => exact Nat.zero_le _
  | cons demand rest ih =>
    change rest.length+1≤(steinerUnaryThinPacketWriterAnswer (steinerThinTraceFieldWords arcs keys ceiling factor samples demand supply)++
      thinQueueTracePackets arcs keys ceiling factor samples rest supply).length
    simp only [steinerUnaryThinPacketWriterAnswer,List.length_append,List.length_cons]
    omega

private theorem thinQueueTracePackets_input {n : ℕ} (arcs keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling factor : List Bool) (samples : List (BinaryThinThresholdRow n)) (requests : List (Fin n × Fin n)) (supply : ℕ) :
    encodeSteinerUnaryThinTrace arcs keys cells ceiling factor samples requests supply=
      steinerUnaryThinLiveTable cells++Sum.inl ()::thinQueueTracePackets arcs keys ceiling factor samples requests supply := by
  rw [steinerThinTraceLayouts_trace]
  rfl

private theorem thinQueueTraceTable_sameLength {n : ℕ} (arcs keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (demand : Fin n × Fin n) (supply : ℕ) :
    (steinerUnaryThinLiveTable (steinerThinLoadStep arcs keys cells ceiling demand supply).1).length=
      (steinerUnaryThinLiveTable cells).length := by
  simpa only [steinerUnaryThinLiveTable,List.length_map] using steinerThinLoadStep_tableLength arcs keys cells ceiling demand supply

private noncomputable def thinQueueTraceOneClock (size : ℕ) : ℕ :=
  steinerUnaryThinLiveSolveClock.eval size+6*size+(steinerUnaryThinPacketWriterFixedCost+9)

/-- A native reveal pays only for the current packet, and a uniform size bound covers every reveal. -/
noncomputable def steinerUnaryThinQueueTraceClock : Polynomial ℕ :=
  Polynomial.X*(steinerUnaryThinLiveSolveClock+Polynomial.C 6*Polynomial.X+
    Polynomial.C (steinerUnaryThinPacketWriterFixedCost+9))+Polynomial.C 1

private noncomputable def thinQueueTraceBounded {n : ℕ} (arcs keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling factor : List Bool) (samples : List (BinaryThinThresholdRow n)) (requests : List (Fin n × Fin n)) (supply : ℕ)
    (shared : ThinQueueTraceFields) (saved : ThinQueueTraceWord) (limit : ℕ) (dimension : n≤limit)
    (agrees : ∀ demand ∈ requests, steinerThinTraceFieldsWithoutEndpoints
      (steinerThinTraceFieldWords arcs keys ceiling factor samples demand supply)=steinerThinTraceFieldsWithoutEndpoints shared)
    (fits : (steinerUnaryThinLiveTable cells).length+(thinQueueTracePackets arcs keys ceiling factor samples requests supply).length+1≤limit) :
    let result := steinerThinNativeTraceFrom arcs keys ceiling factor samples supply requests cells
    ThinQueueTraceRun (steinerUnaryThinQueueStepReady shared (encodeSteinerUnaryThinQueue requests) (steinerUnaryThinLiveTable cells).reverse saved)
      (steinerUnaryThinQueueStepHalted shared (steinerUnaryThinLiveTable result.2).reverse (result.1.reverse++saved))
      (requests.length*thinQueueTraceOneClock limit+1) := by
  induction requests generalizing cells saved with
  | nil =>
    change ThinQueueTraceRun (steinerUnaryThinQueueStepReady shared [] (steinerUnaryThinLiveTable cells).reverse saved)
      (steinerUnaryThinQueueStepHalted shared (steinerUnaryThinLiveTable cells).reverse ([]++saved)) (0*thinQueueTraceOneClock limit+1)
    simpa only [List.nil_append,Nat.zero_mul,Nat.zero_add] using
      steinerUnaryThinQueueStepMachine_empty shared (steinerUnaryThinLiveTable cells).reverse saved
  | cons demand rest ih =>
    let fields := steinerThinTraceFieldWords arcs keys ceiling factor samples demand supply
    let table := steinerUnaryThinLiveTable cells
    let packet := steinerUnaryThinPacketWriterAnswer fields
    let updated := steinerThinLoadStep arcs keys cells ceiling demand supply
    let ending := steinerUnaryThinLiveTable updated.1
    let record := steinerUnaryThinLiveRecord samples factor updated demand
    let later := thinQueueTracePackets arcs keys ceiling factor samples rest supply
    change table.length+(packet++later).length+1≤limit at fits
    rw [List.length_append] at fits
    have endingLength : ending.length=table.length := thinQueueTraceTable_sameLength arcs keys cells ceiling demand supply
    have startFits : table.length+packet.length+1≤limit := by omega
    have nextFits : ending.length+later.length+1≤limit := by omega
    have fixed : steinerThinTraceFieldsWithoutEndpoints fields=steinerThinTraceFieldsWithoutEndpoints shared :=
      agrees demand List.mem_cons_self
    have one := steinerUnaryThinQueueStepMachine_one arcs keys cells ceiling factor samples demand supply rest [] saved
    simp only [List.append_nil] at one
    change ThinQueueTraceRun
      (steinerUnaryThinQueueStepReady fields (encodeSteinerUnaryThinQueue (demand::rest)) table.reverse saved)
      (steinerUnaryThinQueueStepReady fields (encodeSteinerUnaryThinQueue rest) ending.reverse (record.reverse++saved))
      (steinerUnaryThinPacketWriterTime fields+steinerUnaryThinLiveSolveTime (table.length+packet.length+1)+
        2*demand.1.val+2*demand.2.val+9) at one
    have sameReady (queue loads archive : ThinQueueTraceWord) :
        steinerUnaryThinQueueStepReady fields queue loads archive=steinerUnaryThinQueueStepReady shared queue loads archive := by
      unfold steinerUnaryThinQueueStepReady
      rw [fixed]
    rw [sameReady,sameReady] at one
    have following := ih updated.1 (record.reverse++saved) (fun d inRest => agrees d (List.mem_cons_of_mem demand inRest)) nextFits
    have total := thinQueueTraceThen one following
    let laterResult := steinerThinNativeTraceFrom arcs keys ceiling factor samples supply rest updated.1
    change ThinQueueTraceRun _ (steinerUnaryThinQueueStepHalted shared (steinerUnaryThinLiveTable laterResult.2).reverse
      ((record++laterResult.1).reverse++saved)) ((rest.length+1)*thinQueueTraceOneClock limit+1)
    rw [List.reverse_append,List.append_assoc]
    refine ⟨total.toEvalsTo,total.steps_le_m.trans ?_⟩
    have solver := thinQueueTraceEvalMono steinerUnaryThinLiveSolveClock startFits
    change steinerUnaryThinLiveSolveClock.eval (table.length+packet.length+1)≤steinerUnaryThinLiveSolveClock.eval limit at solver
    rw [steinerUnaryThinLiveSolveClock_eval] at solver
    have left := demand.1.isLt.le.trans dimension
    have right := demand.2.isLt.le.trans dimension
    change 2*packet.length+steinerUnaryThinPacketWriterFixedCost+steinerUnaryThinLiveSolveTime (table.length+packet.length+1)+
      2*demand.1.val+2*demand.2.val+9+(rest.length*thinQueueTraceOneClock limit+1) ≤
      (rest.length+1)*thinQueueTraceOneClock limit+1
    have spend : 2*packet.length+steinerUnaryThinPacketWriterFixedCost+steinerUnaryThinLiveSolveTime (table.length+packet.length+1)+
        2*demand.1.val+2*demand.2.val+9≤thinQueueTraceOneClock limit := by
      unfold thinQueueTraceOneClock
      omega
    refine (Nat.add_le_add_right spend (rest.length*thinQueueTraceOneClock limit+1)).trans ?_
    apply le_of_eq
    rw [Nat.succ_mul]
    ac_rfl

/-- The queue runner returns exactly the chronological fractional fold and its service records. -/
noncomputable def steinerUnaryThinQueueStepMachine_trace {n : ℕ} (arcs keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling factor : List Bool) (samples : List (BinaryThinThresholdRow n)) (requests : List (Fin n × Fin n)) (supply : ℕ)
    (shared : ThinQueueTraceFields) (saved : ThinQueueTraceWord)
    (agrees : ∀ demand ∈ requests, steinerThinTraceFieldsWithoutEndpoints
      (steinerThinTraceFieldWords arcs keys ceiling factor samples demand supply)=steinerThinTraceFieldsWithoutEndpoints shared) :
    let size := n+(encodeSteinerUnaryThinTrace arcs keys cells ceiling factor samples requests supply).length
    let result := steinerThinNativeTraceFrom arcs keys ceiling factor samples supply requests cells
    ThinQueueTraceRun (steinerUnaryThinQueueStepReady shared (encodeSteinerUnaryThinQueue requests) (steinerUnaryThinLiveTable cells).reverse saved)
      (steinerUnaryThinQueueStepHalted shared (steinerUnaryThinLiveTable result.2).reverse (result.1.reverse++saved))
      (steinerUnaryThinQueueTraceClock.eval size) := by
  intro size result
  let table := steinerUnaryThinLiveTable cells
  let packets := thinQueueTracePackets arcs keys ceiling factor samples requests supply
  have layout : size=n+table.length+packets.length+1 := by
    simp only [size,thinQueueTracePackets_input,table,packets,List.length_append,List.length_cons]
    omega
  have count := thinQueueTracePackets_count arcs keys ceiling factor samples requests supply
  change requests.length≤packets.length at count
  have full := thinQueueTraceBounded arcs keys cells ceiling factor samples requests supply shared saved size (by omega)
    agrees (by change table.length+packets.length+1≤size; omega)
  have enough : requests.length≤size := by omega
  refine ⟨full.toEvalsTo,full.steps_le_m.trans ?_⟩
  simp only [steinerUnaryThinQueueTraceClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right (thinQueueTraceOneClock size) enough) 1

end OnlineReachabilityPreservers
