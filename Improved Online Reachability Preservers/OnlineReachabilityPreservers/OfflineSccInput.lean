import OnlineReachabilityPreservers.OfflineSccMount

/-! Load the two original streams and handle the empty request set before installing connectors. -/

namespace OnlineReachabilityPreservers.OfflineScc
open OfflineNativeDecision (Symbol Word flag token rows bits Arc)
open StateTransition Turing Turing.TM2.Stmt
open StackMachineTag (Program)

open OfflineController (Port greedy divider graphWord queue)
variable (A : Prepare) (B : Lift)
variable {n : ℕ}

def initial (raw : Word) : Left := Function.update blank 52 raw
def inputs (raw requests : Word) : Left := Function.update (initial raw) 63 requests
def rawGraph (G : List (Arc n)) := graphWord G ++ [sep]

theorem init_state (raw : Word) :
    initList (machine A B) raw = state A B .start (box (initial raw) blank blank [] []) := by
  apply congrArg (TM2.Cfg.mk (some (Label.start : Label A B)) (idle A B))
  funext k
  rcases k with i|i|i|(_|_) <;> try rfl
  fin_cases i <;> rfl

def skip (G : List (Arc n)) :
    Run A B .start (box (initial (input G [])) blank blank [] [])
      .finish (box (initial (input G [])) blank blank [] []) 1 :=
  ⟨⟨1,rfl⟩,le_rfl⟩

def loadRun (G D : List (Arc n)) (live : D ≠ []) :
    Run A B .start (box (initial (input G D)) blank blank [] [])
      (.prep A.entry) (box (inputs (rawGraph G) (rows D)) blank blank [] []) ((rows D).length+2) := by
  let t := box (initial (input G D)) blank blank [] []
  have bytes := OfflineController.rows_complete D
  have nz : (rows D).reverse ≠ [] := by
    intro h
    have empty := congrArg List.length h
    rw [List.length_reverse,List.length_nil] at empty
    exact live (List.length_eq_zero_iff.mp (by omega))
  have allowed : ∀ x ∈ (rows D).reverse, x ≠ divider := by
    intro x hx e
    exact bytes.2 (e ▸ List.mem_reverse.mp hx)
  have flagCheck : decide ((input G D).head? = some divider) = false := by
    unfold input
    cases h : (rows D).reverse with
    | nil => contradiction
    | cons x xs =>
      have diff := allowed x (by rw [h]; simp)
      simp [diff]
  have first : Run A B .start t .split t 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (cond (decide ((input G D).head? = some divider)) (state A B .finish t)
      (state A B .split t)) = _
    rw [flagCheck]
    rfl
  have ok : ∀ x ∈ (rows D).reverse, (splitStage A B).accept (some x) = true := by
    intro x hx
    simpa only [StackPrefixMove.accept,splitStage,shift,decide_eq_true_eq,ne_eq,Option.some.injEq]
      using allowed x hx
  have step := (splitStage A B).run (host := code A B) rfl (rows D).reverse
    (divider :: rawGraph G) t rfl ok rfl
  have after : (splitStage A B).afterTapes (rows D).reverse (divider :: rawGraph G) t =
      box (inputs (rawGraph G) (rows D)) blank blank [] [] := by
    change Function.update (Function.update t (u 63) ([] ++ (rows D).reverse.reverse ++ []))
        (u 52) (rawGraph G) = _
    unfold t
    rw [List.reverse_reverse,List.nil_append,List.append_nil,set_u,set_u]
    have eq : Function.update (Function.update (initial (input G D)) 63 (rows D)) 52 (rawGraph G) =
        inputs (rawGraph G) (rows D) := by
      funext i
      fin_cases i <;> rfl
    rw [eq]
  rw [after,List.length_reverse] at step
  simpa only [Nat.add_comm 1] using chain first (show Run A B .split t (.prep A.entry)
    (box (inputs (rawGraph G) (rows D)) blank blank [] []) ((rows D).length+1) from step)

end OnlineReachabilityPreservers.OfflineScc
