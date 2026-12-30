import OnlineReachabilityPreservers.OfflineNativeFrames

/-! Pop exactly one unary row, assemble a trial graph and route an ordered reply. -/

namespace OnlineReachabilityPreservers.OfflineController
open OfflineNativeDecision (Symbol Word flag token rows bits Arc)
open StateTransition Turing Turing.TM2.Stmt
open StackMachineTag (Program)
variable (C : Sorter) (B : Batch)


def tally (i : ℕ) := List.replicate i (flag true)
def prefixWord (n : ℕ) := tally n ++ [token none]

def headerRun (n : ℕ) (q pending : Word) :
    Run C B .header {pending := prefixWord n ++ pending, demands := q}
      (some (.copy true .pending)) {header := (prefixWord n).reverse, pending, demands := q} (n+1) := by
  let s : Frame := {pending := prefixWord n ++ pending, demands := q}
  have run := (readHeader C B).runUnary (host := program C B) rfl (flag true) n (token none::pending)
    (tapes s) (by change prefixWord n ++ pending = _; simp [prefixWord,tally]) rfl rfl
  have after : (readHeader C B).afterTapes (tally n) (token none::pending) (tapes s) =
      tapes {header := (prefixWord n).reverse, pending, demands := q} := by
    change Function.update (Function.update (tapes s) (a 0)
      ([token none] ++ (tally n).reverse ++ [])) (c 0) pending = _
    rw [set_header,set_pending,List.append_nil,prefixWord,List.reverse_append]
    rfl
  unfold tally at after
  rw [after] at run
  exact run

def popRun {n : ℕ} (e : Arc n) (pending kept header demands base : Word) :
    Run C B .next {pending := rows [e] ++ pending, kept, header, demands, base}
      (some (.copy false .pending)) {pending, kept, header, demands, base, edge := (rows [e]).reverse}
      ((rows [e]).length+1) := by
  obtain ⟨u,v⟩ := e
  let s : Frame := {pending := rows [(u,v)] ++ pending, kept, header, demands, base}
  let mid : Frame := {pending := tally v.val ++ token none::pending, kept, header, demands, base, edge := token none :: (tally u.val).reverse}
  have probe : Run C B .next s (some .source) s 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    have live : (tapes s (c 0)).head?.isSome = true := by
      change (rows [(u,v)] ++ pending).head?.isSome = true
      rw [rows]
      cases u.val <;> rfl
    change some (TM2.stepAux (program C B .next) (idle C B) (tapes s)) = _
    simp only [program,TM2.stepAux,live,Bool.cond_true]
    rfl
  have src := (readSource C B).runUnary (host := program C B) rfl (flag true) u.val
    (token none::mid.pending) (tapes s) (by
      change rows [(u,v)] ++ pending = _
      simp [rows,mid,tally]) rfl rfl
  have srcEnd : (readSource C B).afterTapes (tally u.val) (token none::mid.pending) (tapes s) = tapes mid := by
    change Function.update (Function.update (tapes s) (d 3)
      ([token none] ++ (tally u.val).reverse ++ [])) (c 0) mid.pending = _
    rw [set_edge,set_pending,List.append_nil]
    rfl
  unfold tally at srcEnd
  rw [srcEnd] at src
  have tgt := (readTarget C B).runUnary (host := program C B) rfl (flag true) v.val
    (token none::pending) (tapes mid) rfl rfl rfl
  let final : Frame := {pending, kept, header, demands, base, edge := (rows [(u,v)]).reverse}
  have tgtEnd : (readTarget C B).afterTapes (tally v.val) (token none::pending) (tapes mid) =
      tapes final := by
    change Function.update (Function.update (tapes mid) (d 3)
      ([token none] ++ (tally v.val).reverse ++ mid.edge)) (c 0) pending = _
    rw [set_edge,set_pending]
    simp [final,mid,rows,tally]
  unfold tally at tgtEnd
  rw [tgtEnd] at tgt
  have left : Run C B .source s (some .target) mid (u.val+1) := src
  have right : Run C B .target mid (some (.copy false .pending)) final (v.val+1) := tgt
  rw [show (rows [(u,v)]).length+1 = 1+(u.val+1)+(v.val+1) by simp [rows]; omega]
  exact chain (chain probe left) right

def prepRun (f : Bool) (s : Frame) (scratch : s.scratch = []) (tmp : s.tmp = [])
    (query : s.query = []) (graph : s.graph = []) :
    Run C B (.copy f .pending) s (some (.reach f B.entry))
      {s with query := s.demands, graph := s.header.reverse ++ (s.kept ++ s.pending)}
      (3*s.pending.length+3+(3*s.kept.length+3)+(2*s.header.length+2)+(3*s.demands.length+3)) := by
  have start := copy_pending C B f s scratch tmp
  rw [graph,List.append_nil] at start
  have next := chain start (copy_kept C B f _ scratch tmp)
  have hd := chain next (copy_header C B f _ scratch)
  have all := chain hd (copy_demands C B f _ scratch tmp)
  simp only [query,List.append_nil] at all
  exact all

def wipeRun (f : Bool) (s : Frame) (w : Word) :
    Run C B (.wipe f) {s with graph := w} (some (.reverseBits f)) {s with graph := []} (w.length+1) := by
  induction w with
  | nil =>
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (⟨some (.reverseBits f),idle C B,
      Function.update (tapes {s with graph := []}) (b 3) []⟩ : (controller C B).Cfg) = _
    rw [set_graph]
    rfl
  | cons x w ih =>
    have one : Run C B (.wipe f) {s with graph := x::w} (some (.wipe f)) {s with graph := w} 1 := by
      refine ⟨⟨1,?_⟩,le_rfl⟩
      change some (⟨some (.wipe f),idle C B,
        Function.update (tapes {s with graph := x::w}) (b 3) w⟩ : (controller C B).Cfg) = _
      rw [set_graph]
      rfl
    simpa only [List.length_cons,Nat.add_comm 1] using chain one ih

def route_base (s : Frame) (w : Word) (vacant : s.tmp = []) (clear : s.base = []) :
    Run C B (.reverseBits true) {s with answer := w} (some .next)
      {s with answer := [], base := w} (2*w.length+2) := by
  let x := {s with answer := w}
  let y := {s with answer := [], tmp := w.reverse}
  have first := (reverseBits C B true).runAll (host := program C B) rfl w (tapes x) rfl rfl
  have mid : (reverseBits C B true).afterTapes w [] (tapes x) = tapes y := by
    change Function.update (Function.update (tapes x) (a 4) ([] ++ w.reverse ++ s.tmp)) (b 37) [] = _
    rw [vacant,List.nil_append,List.append_nil,set_tmp,set_answer]
  rw [mid] at first
  have last := (deliver C B true).runAll (host := program C B) rfl w.reverse (tapes y) rfl rfl
  have done : (deliver C B true).afterTapes w.reverse [] (tapes y) =
      tapes {s with answer := [], base := w} := by
    change Function.update (Function.update (tapes y) (d 0) ([] ++ w.reverse.reverse ++ s.base)) (a 4) [] = _
    rw [clear,List.reverse_reverse,List.nil_append,List.append_nil,set_base,set_tmp]
    exact congrArg (fun v => tapes {s with answer := [], base := w, tmp := v}) vacant.symm
  rw [done,List.length_reverse] at last
  have f1 : Run C B (.reverseBits true) x (some (.deliver true)) y (w.length+1) := first
  have f2 : Run C B (.deliver true) y (some .next) {s with answer := [], base := w} (w.length+1) := last
  rw [show 2*w.length+2=w.length+1+(w.length+1) by omega]
  exact chain f1 f2

def route_trial (s : Frame) (w : Word) (vacant : s.tmp = []) (clear : s.trial = []) :
    Run C B (.reverseBits false) {s with answer := w} (some (.compare D.main))
      {s with answer := [], trial := w} (2*w.length+2) := by
  let x := {s with answer := w}
  let y := {s with answer := [], tmp := w.reverse}
  have first := (reverseBits C B false).runAll (host := program C B) rfl w (tapes x) rfl rfl
  have mid : (reverseBits C B false).afterTapes w [] (tapes x) = tapes y := by
    change Function.update (Function.update (tapes x) (a 4) ([] ++ w.reverse ++ s.tmp)) (b 37) [] = _
    rw [vacant,List.nil_append,List.append_nil,set_tmp,set_answer]
  rw [mid] at first
  have last := (deliver C B false).runAll (host := program C B) rfl w.reverse (tapes y) rfl rfl
  have done : (deliver C B false).afterTapes w.reverse [] (tapes y) =
      tapes {s with answer := [], trial := w} := by
    change Function.update (Function.update (tapes y) (d 1) ([] ++ w.reverse.reverse ++ s.trial)) (a 4) [] = _
    rw [clear,List.reverse_reverse,List.nil_append,List.append_nil,set_trial,set_tmp]
    exact congrArg (fun v => tapes {s with answer := [], trial := w, tmp := v}) vacant.symm
  rw [done,List.length_reverse] at last
  have f1 : Run C B (.reverseBits false) x (some (.deliver false)) y (w.length+1) := first
  have f2 : Run C B (.deliver false) y (some (.compare D.main)) {s with answer := [], trial := w} (w.length+1) := last
  rw [show 2*w.length+2=w.length+1+(w.length+1) by omega]
  exact chain f1 f2

def commitRun (s : Frame) (w : Word) :
    Run C B .commit {s with chosen := w.reverse} (some .next)
      {s with chosen := [], kept := w ++ s.kept} (w.length+1) := by
  let x := {s with chosen := w.reverse}
  have mv := (commit C B).runAll (host := program C B) rfl w.reverse (tapes x) rfl rfl
  have done : (commit C B).afterTapes w.reverse [] (tapes x) = tapes {s with chosen := [], kept := w ++ s.kept} := by
    change Function.update (Function.update (tapes x) (a 2) ([] ++ w.reverse.reverse ++ s.kept)) (d 6) [] = _
    rw [List.reverse_reverse,List.nil_append,set_kept,set_chosen]
  rw [done,List.length_reverse] at mv
  exact mv

end OnlineReachabilityPreservers.OfflineController
