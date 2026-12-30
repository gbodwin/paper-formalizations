import OnlineReachabilityPreservers.OfflineNativeController

/-! Tape operations and batch input framing for the native deletion controller. -/

namespace OnlineReachabilityPreservers.OfflineController
open OfflineNativeDecision (Symbol Word flag token rows bits Arc)
open StateTransition Turing Turing.TM2.Stmt
open StackMachineTag (Program)
variable (C : Sorter) (B : Batch)

theorem set_pending (f : Frame) (w : Word) :
    Function.update (tapes f) (c 0) w = tapes { f with pending := w } := by
  funext i
  rcases i with i|i|i|i
  · fin_cases i <;> rfl
  · rfl
  · rfl
  · rfl

theorem set_query (f : Frame) (w : Word) :
    Function.update (tapes f) (b 0) w = tapes { f with query := w } := by
  funext i
  rcases i with i|i|i|i
  · rfl
  · fin_cases i <;> rfl
  · rfl
  · rfl

theorem set_graph (f : Frame) (w : Word) :
    Function.update (tapes f) (b 3) w = tapes { f with graph := w } := by
  funext i
  rcases i with i|i|i|i
  · rfl
  · fin_cases i <;> rfl
  · rfl
  · rfl

theorem set_answer (f : Frame) (w : Word) :
    Function.update (tapes f) (b 37) w = tapes { f with answer := w } := by
  funext i
  rcases i with i|i|i|i
  · rfl
  · fin_cases i <;> rfl
  · rfl
  · rfl

theorem set_base (f : Frame) (w : Word) :
    Function.update (tapes f) (d 0) w = tapes { f with base := w } := by
  funext i
  rcases i with i|i|i|i
  · rfl
  · rfl
  · fin_cases i <;> rfl
  · rfl

theorem set_trial (f : Frame) (w : Word) :
    Function.update (tapes f) (d 1) w = tapes { f with trial := w } := by
  funext i
  rcases i with i|i|i|i
  · rfl
  · rfl
  · fin_cases i <;> rfl
  · rfl

theorem set_edge (f : Frame) (w : Word) :
    Function.update (tapes f) (d 3) w = tapes { f with edge := w } := by
  funext i
  rcases i with i|i|i|i
  · rfl
  · rfl
  · fin_cases i <;> rfl
  · rfl

theorem set_chosen (f : Frame) (w : Word) :
    Function.update (tapes f) (d 6) w = tapes { f with chosen := w } := by
  funext i
  rcases i with i|i|i|i
  · rfl
  · rfl
  · fin_cases i <;> rfl
  · rfl

theorem set_header (f : Frame) (w : Word) :
    Function.update (tapes f) (a 0) w = tapes { f with header := w } := by
  funext i
  rcases i with i|i|i|i
  · rfl
  · rfl
  · rfl
  · fin_cases i <;> rfl

theorem set_demands (f : Frame) (w : Word) :
    Function.update (tapes f) (a 1) w = tapes { f with demands := w } := by
  funext i
  rcases i with i|i|i|i
  · rfl
  · rfl
  · rfl
  · fin_cases i <;> rfl

theorem set_kept (f : Frame) (w : Word) :
    Function.update (tapes f) (a 2) w = tapes { f with kept := w } := by
  funext i
  rcases i with i|i|i|i
  · rfl
  · rfl
  · rfl
  · fin_cases i <;> rfl

theorem set_tmp (f : Frame) (w : Word) :
    Function.update (tapes f) (a 4) w = tapes { f with tmp := w } := by
  funext i
  rcases i with i|i|i|i
  · rfl
  · rfl
  · rfl
  · fin_cases i <;> rfl

def copy_pending (f : Bool) (s : Frame) (vacant : s.scratch = []) (clear : s.tmp = []) :
    Run C B (.copy f .pending) s (some (.copy f .kept))
      { s with graph := s.pending ++ s.graph } (3*s.pending.length+3) := by
  have cp := (copy C B f .pending).run (host := program C B) rfl rfl s.pending (tapes s) rfl vacant
  change EvalsToInTime (controller C B).step (cfg C B (some (.copy f .pending)) s)
    (some ⟨some (.send f .pending),idle C B,Function.update (tapes s) (a 4)
      (s.pending.reverse ++ s.tmp)⟩) _ at cp
  rw [set_tmp,clear,List.append_nil] at cp
  let mid := { s with tmp := s.pending.reverse }
  have mv := (send C B f .pending).runAll (host := program C B) rfl s.pending.reverse (tapes mid) rfl rfl
  have done : (send C B f .pending).afterTapes s.pending.reverse [] (tapes mid) =
      tapes { s with graph := s.pending ++ s.graph } := by
    change Function.update (Function.update (tapes mid) (b 3)
      ([] ++ s.pending.reverse.reverse ++ s.graph)) (a 4) [] = _
    rw [List.nil_append,List.reverse_reverse,set_graph,set_tmp]
    exact congrArg (fun v => tapes { s with graph := s.pending ++ s.graph, tmp := v }) clear.symm
  rw [done,List.length_reverse] at mv
  have first : Run C B (.copy f .pending) s (some (.send f .pending)) mid (2*s.pending.length+2) := cp
  have last : Run C B (.send f .pending) mid (some (.copy f .kept))
      { s with graph := s.pending ++ s.graph } (s.pending.length+1) := mv
  rw [show 3*s.pending.length+3 = 2*s.pending.length+2+(s.pending.length+1) by omega]
  exact chain first last

def copy_kept (f : Bool) (s : Frame) (vacant : s.scratch = []) (clear : s.tmp = []) :
    Run C B (.copy f .kept) s (some (.copy f .header))
      { s with graph := s.kept ++ s.graph } (3*s.kept.length+3) := by
  have cp := (copy C B f .kept).run (host := program C B) rfl rfl s.kept (tapes s) rfl vacant
  change EvalsToInTime (controller C B).step (cfg C B (some (.copy f .kept)) s)
    (some ⟨some (.send f .kept),idle C B,Function.update (tapes s) (a 4)
      (s.kept.reverse ++ s.tmp)⟩) _ at cp
  rw [set_tmp,clear,List.append_nil] at cp
  let mid := { s with tmp := s.kept.reverse }
  have mv := (send C B f .kept).runAll (host := program C B) rfl s.kept.reverse (tapes mid) rfl rfl
  have done : (send C B f .kept).afterTapes s.kept.reverse [] (tapes mid) =
      tapes { s with graph := s.kept ++ s.graph } := by
    change Function.update (Function.update (tapes mid) (b 3)
      ([] ++ s.kept.reverse.reverse ++ s.graph)) (a 4) [] = _
    rw [List.nil_append,List.reverse_reverse,set_graph,set_tmp]
    exact congrArg (fun v => tapes { s with graph := s.kept ++ s.graph, tmp := v }) clear.symm
  rw [done,List.length_reverse] at mv
  have first : Run C B (.copy f .kept) s (some (.send f .kept)) mid (2*s.kept.length+2) := cp
  have last : Run C B (.send f .kept) mid (some (.copy f .header))
      { s with graph := s.kept ++ s.graph } (s.kept.length+1) := mv
  rw [show 3*s.kept.length+3 = 2*s.kept.length+2+(s.kept.length+1) by omega]
  exact chain first last

def copy_demands (f : Bool) (s : Frame) (vacant : s.scratch = []) (clear : s.tmp = []) :
    Run C B (.copy f .demands) s (some (.reach f B.entry))
      { s with query := s.demands ++ s.query } (3*s.demands.length+3) := by
  have cp := (copy C B f .demands).run (host := program C B) rfl rfl s.demands (tapes s) rfl vacant
  change EvalsToInTime (controller C B).step (cfg C B (some (.copy f .demands)) s)
    (some ⟨some (.send f .demands),idle C B,Function.update (tapes s) (a 4)
      (s.demands.reverse ++ s.tmp)⟩) _ at cp
  rw [set_tmp,clear,List.append_nil] at cp
  let mid := { s with tmp := s.demands.reverse }
  have mv := (send C B f .demands).runAll (host := program C B) rfl s.demands.reverse (tapes mid) rfl rfl
  have done : (send C B f .demands).afterTapes s.demands.reverse [] (tapes mid) =
      tapes { s with query := s.demands ++ s.query } := by
    change Function.update (Function.update (tapes mid) (b 0)
      ([] ++ s.demands.reverse.reverse ++ s.query)) (a 4) [] = _
    rw [List.nil_append,List.reverse_reverse,set_query,set_tmp]
    exact congrArg (fun v => tapes { s with query := s.demands ++ s.query, tmp := v }) clear.symm
  rw [done,List.length_reverse] at mv
  have first : Run C B (.copy f .demands) s (some (.send f .demands)) mid (2*s.demands.length+2) := cp
  have last : Run C B (.send f .demands) mid (some (.reach f B.entry))
      { s with query := s.demands ++ s.query } (s.demands.length+1) := mv
  rw [show 3*s.demands.length+3 = 2*s.demands.length+2+(s.demands.length+1) by omega]
  exact chain first last

def copy_header (f : Bool) (s : Frame) (vacant : s.scratch = []) :
    Run C B (.copy f .header) s (some (.copy f .demands))
      { s with graph := s.header.reverse ++ s.graph } (2*s.header.length+2) := by
  have cp := (copy C B f .header).run (host := program C B) rfl rfl s.header (tapes s) rfl vacant
  change EvalsToInTime (controller C B).step (cfg C B (some (.copy f .header)) s)
    (some ⟨some (.copy f .demands),idle C B,Function.update (tapes s) (b 3)
      (s.header.reverse ++ s.graph)⟩) _ at cp
  rw [set_graph] at cp
  exact cp


end OnlineReachabilityPreservers.OfflineController
