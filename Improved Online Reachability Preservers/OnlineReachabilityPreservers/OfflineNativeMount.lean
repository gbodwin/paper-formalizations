import OnlineReachabilityPreservers.OfflineNativeTransfer

/-! Control returns and exact tape interfaces to native workers. -/

namespace OnlineReachabilityPreservers.OfflineController
open OfflineNativeDecision (Symbol Word flag token rows bits Arc)
open StateTransition Turing Turing.TM2.Stmt
open StackMachineTag (Program)
variable (C : Sorter) (B : Batch)

open StackIndexEmbedding

def queue {n : ℕ} (qs : List (Arc n)) : Word := rows qs ++ [.inr (.inl false)]
def graphWord {n : ℕ} (xs : List (Arc n)) : Word := prefixWord n ++ rows xs
def batchTapes (q g answer : Word) (i : Fin 38) : Word :=
  if i=0 then q else if i=3 then g else if i=37 then answer else []

abbrev BatchRun (input graph answer : Word) (ticks : ℕ) :=
  EvalsToInTime (TM2.step B.code) ⟨some B.entry,B.init,batchTapes input graph []⟩
    (some ⟨none,B.init,batchTapes [] graph answer⟩) ticks

noncomputable def batchCall (first : Bool) (s : Frame) {q g reply : Word} {ticks : ℕ}
    (run : BatchRun B q g reply ticks) :
    Run C B (.reach first B.entry) {s with query := q, graph := g, answer := []}
      (some (.wipe first)) {s with query := [], graph := g, answer := reply} ticks := by
  let tag := batchTag C B first
  have r := mountedReturn_run b tag (.wipe first) (tapes s) (base := B.code) (host := program C B)
    (fun _ => rfl) run
  have same (x y z : Word) : tapesAt b (fun i => (batchTapes x y z i).map tag.writeSymbol)
      (tapes s) = tapes {s with query := x, graph := y, answer := z} := by
    funext port
    rcases port with i | i | i | i
    · rw [tapesAt_extra _ _ _ (by intro j h; cases h)]
      rfl
    · change tapesAt b _ _ (b i) = _
      rw [tapesAt_image]
      exact List.map_id _
    · rw [tapesAt_extra _ _ _ (by intro j h; cases h)]
      rfl
    · rw [tapesAt_extra _ _ _ (by intro j h; cases h)]
      rfl
  change EvalsToInTime (controller C B).step
    ⟨some (.reach first B.entry),idle C B,tapesAt b (fun i => (batchTapes q g [] i).map tag.writeSymbol) (tapes s)⟩
    (some ⟨some (.wipe first),idle C B,tapesAt b (fun i => (batchTapes [] g reply i).map tag.writeSymbol) (tapes s)⟩) ticks at r
  rw [same,same] at r
  exact r

noncomputable def chooseCall (s : Frame) (base trial edge winner : Word) {ticks : ℕ}
    (run : OfflineNativeDecision.Run (OfflineNativeDecision.start base trial edge [])
      (OfflineNativeDecision.halted base winner) ticks) :
    Run C B (.compare D.main) {s with base, trial, edge, chosen := []}
      (some .commit) {s with base, trial := [], edge := [], chosen := winner} ticks := by
  let tag := decisionTag C B
  have r := mountedReturn_run d tag .commit (tapes s) (base := D.m) (host := program C B)
    (fun _ => rfl) run
  let v (x y z : Word) : Fin 7 → Word := ![base,x,[],y,[],[],z]
  have same (x y z : Word) : tapesAt d (fun i => (v x y z i).map tag.writeSymbol)
      (tapes s) = tapes {s with base, trial := x, edge := y, chosen := z} := by
    funext port
    rcases port with i | i | i | i
    · rw [tapesAt_extra _ _ _ (by intro j h; cases h)]
      rfl
    · rw [tapesAt_extra _ _ _ (by intro j h; cases h)]
      rfl
    · change tapesAt d _ _ (d i) = _
      rw [tapesAt_image]
      exact List.map_id _
    · rw [tapesAt_extra _ _ _ (by intro j h; cases h)]
      rfl
  change EvalsToInTime (controller C B).step
    ⟨some (.compare D.main),idle C B,tapesAt d (fun i => (v trial edge [] i).map tag.writeSymbol) (tapes s)⟩
    (some ⟨some .commit,idle C B,tapesAt d (fun i => (v [] [] winner i).map tag.writeSymbol) (tapes s)⟩) ticks at r
  rw [same,same] at r
  exact r

abbrev SortRun (input output : List Small) (ticks : ℕ) :=
  EvalsToInTime (TM2.step C.code) ⟨some C.entry,C.init,fun i => if i=5 then input else []⟩
    (some ⟨none,C.init,fun i => if i=0 then output else []⟩) ticks

noncomputable def sortCall (q : Word) {input output : List Small} {ticks : ℕ}
    (run : SortRun C input output ticks) :
    Run C B (.sort C.entry) {raw := input.map pack, demands := q}
      (some .header) {pending := output.map pack, demands := q} ticks := by
  let tag := sortTag C B
  let extra := tapes {demands := q}
  have r := mountedReturn_run c tag .header extra (base := C.code) (host := program C B)
    (fun _ => rfl) run
  have vacant : ∀ i, extra (c i) = [] := by intro i; fin_cases i <;> rfl
  have init := mountedReturn_mappedSingleton c tag .header extra vacant
    ⟨some C.entry,C.init,fun i => if i=5 then input else []⟩ 5 input (.sort C.entry) (idle C B) rfl rfl (fun _ => rfl)
  have finish := mountedReturn_mappedSingleton c tag .header extra vacant
    ⟨none,C.init,fun i => if i=0 then output else []⟩ 0 output .header (idle C B) rfl rfl (fun _ => rfl)
  rw [init,finish] at r
  have raw : Function.update extra (c 5) (input.map tag.writeSymbol) =
      tapes {raw := input.map pack, demands := q} := by
    funext i
    rcases i with j|j
    · fin_cases j <;> rfl
    · rcases j with j|j|j <;> rfl
  rw [raw] at r
  unfold extra at r
  rw [set_pending] at r
  exact r

end OnlineReachabilityPreservers.OfflineController
