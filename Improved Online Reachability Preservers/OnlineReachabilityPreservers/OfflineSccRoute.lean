import OnlineReachabilityPreservers.OfflineSccInput

/-! Serialize the quotient, run native deletion, then prepare the original graph and lift keys. -/
namespace OnlineReachabilityPreservers.OfflineScc
open OfflineNativeDecision (Symbol Word flag token rows bits Arc)
open StateTransition Turing Turing.TM2.Stmt
open StackMachineTag (Program)

open OfflineController (Port greedy divider graphWord queue)
variable (A : Prepare) (B : Lift)
variable {n : ℕ}

def readyToPrune (x : Left) := Function.update (Function.update x 64 []) 63 []
def onlyIn (g : Word) : Mid := Function.update blank greedy.k₀ g
def onlyOut (g : Word) : Mid := Function.update blank greedy.k₁ g

def prepareCore (x : Left) (K P : List (Arc n)) (hg : x 64 = graphWord K)
    (hp : x 63 = rows P) :
    Run A B .graphRev (box x blank blank [] []) (.prune greedy.main)
      (box (readyToPrune x) (onlyIn (OfflineController.encode K P)) blank [] [])
      ((graphWord K).length+1+((graphWord K).length+1)+((rows P).length+1)) := by
  let g := graphWord K
  let a := Function.update x 64 []
  have one := route (A := A) (B := B) (i := u 64) (j := tmp) (h := by decide)
    (l := .graphRev) (k := .graph) (prefixes := []) rfl
    (box x blank blank [] []) (g) ([]) hg rfl
  rw [List.nil_append,List.append_nil,set_tmp,set_u] at one
  have two := route (A := A) (B := B) (i := tmp) (j := v greedy.k₀) (h := by decide)
    (l := .graph) (k := .project) (prefixes := [divider]) rfl
    (box a blank blank g.reverse []) (g.reverse) ([]) rfl rfl
  rw [List.reverse_reverse,List.singleton_append,List.append_nil,set_v,set_tmp,List.length_reverse] at two
  have three := route (A := A) (B := B) (i := u 63) (j := v greedy.k₀) (h := by decide)
    (l := .project) (k := (.prune greedy.main)) (prefixes := [sep]) rfl
    (box a (onlyIn (divider::g)) blank [] []) (rows P) (divider::g) hp rfl
  rw [set_v,set_u,onlyIn,Function.update_idem] at three
  have shape : [sep] ++ (rows P).reverse ++ divider::g = OfflineController.encode K P := by
    simp only [OfflineController.encode,queue,List.reverse_append,List.reverse_singleton,sep,g]
  rw [shape] at three
  exact chain (chain one two) three

noncomputable def pruneRun (x : Left) (K P : List (Arc n)) :
    Run A B (.prune greedy.main) (box x (onlyIn (OfflineController.encode K P)) blank [] [])
      .seed (box x (onlyOut (rows (OfflineController.result K P))) blank [] [])
      (OfflineController.tapeClock.eval (OfflineController.encode K P).length) := by
  have run := OfflineController.tapeRun K P
  let raw := OfflineController.encode K P
  let output := rows (OfflineController.result K P)
  have start : initList greedy raw = ⟨some greedy.main,greedy.initialState,onlyIn raw⟩ := by
    apply congrArg (TM2.Cfg.mk (some greedy.main) greedy.initialState)
    funext i
    rcases i with j|j|j|j <;> fin_cases j <;> rfl
  have stop : haltList greedy output = ⟨none,greedy.initialState,onlyOut output⟩ := by
    apply congrArg (TM2.Cfg.mk none greedy.initialState)
    funext i
    rcases i with j|j|j|j <;> fin_cases j <;> rfl
  change EvalsToInTime greedy.step (initList greedy raw) (some (haltList greedy output)) _ at run
  rw [start,stop] at run
  exact mount_v A B x blank run

def seeds : Right := Function.update (Function.update blank 52 [sep]) 63 [sep]
def keysInput (raw keys : Word) : Right := Function.update (Function.update blank 52 raw) 63 keys
def afterCore (x : Left) := Function.update x 53 []

def prepareLift (x : Left) (G H : List (Arc n)) (hg : x 53 = (graphWord G).reverse) :
    Run A B .seed (box x (onlyOut (rows H)) blank [] []) (.expand B.entry)
      (box (afterCore x) blank (keysInput (rawGraph G) (queue H)) [] [])
      (1+((graphWord G).length+1)+((rows H).length+1)+((rows H).length+1)) := by
  let g := graphWord G
  let q := rows H
  let t := Function.update seeds 52 (rawGraph G)
  have seed : Run A B .seed (box x (onlyOut q) blank [] []) .archive
      (box x (onlyOut q) seeds [] []) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (state A B .archive (Function.update
      (Function.update (box x (onlyOut q) blank [] []) (w 52) [sep]) (w 63) [sep])) = _
    rw [set_w,set_w]
    rfl
  have one := route (A := A) (B := B) (i := u 53) (j := w 52) (h := by decide)
    (l := .archive) (k := .keysRev) (prefixes := []) rfl
    (box x (onlyOut q) seeds [] []) (g.reverse) ([sep]) hg rfl
  rw [List.reverse_reverse,List.nil_append,set_w,set_u,List.length_reverse] at one
  have two := route (A := A) (B := B) (i := v greedy.k₁) (j := tmp) (h := by decide)
    (l := .keysRev) (k := .keys) (prefixes := []) rfl
    (box (afterCore x) (onlyOut q) t [] []) (q) ([]) rfl rfl
  have reset : Function.update (onlyOut q) greedy.k₁ [] = blank := by
    unfold onlyOut
    rw [Function.update_idem]
    exact Function.update_eq_self ..
  rw [List.nil_append,List.append_nil,set_tmp,set_v,reset] at two
  have three := route (A := A) (B := B) (i := tmp) (j := w 63) (h := by decide)
    (l := .keys) (k := (.expand B.entry)) (prefixes := []) rfl
    (box (afterCore x) blank t q.reverse []) (q.reverse) ([sep]) rfl rfl
  have layout : Function.update t 63 (q ++ [sep]) = keysInput (rawGraph G) (queue H) := by
    funext i
    fin_cases i <;> rfl
  rw [List.reverse_reverse,List.nil_append,set_w,set_tmp,layout,List.length_reverse] at three
  exact chain (chain (chain seed one) two) three

end OnlineReachabilityPreservers.OfflineScc
