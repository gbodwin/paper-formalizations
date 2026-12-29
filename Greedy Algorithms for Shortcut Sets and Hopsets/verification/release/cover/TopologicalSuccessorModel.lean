import ReleaseTopologicalSuccessors
import GreedyShortcuts.ChainCoverInputOrder

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open Topological

def topologicalPairs {n : ℕ} (edges : List (Fin n × Fin n)) : List (ℕ × ℕ) :=
  edges.map (fun e => (e.1.val,e.2.val))

def worklistStackWords {n : ℕ} (ready : List (Fin n)) : List ℕ := ready.reverse.map Fin.val

def worklistDegreeAt {n : ℕ} (st : Topological.State n) (v : ℕ) : ℕ :=
  if h : v < n then st.degree[v] else 0

@[simp] theorem worklistDegreeAt_val {n : ℕ} (st : Topological.State n) (v : Fin n) :
    worklistDegreeAt st v.val = st.degree[v.val] := by
  simp [worklistDegreeAt,v.isLt]

theorem worklistStackWords_cons {n : ℕ} (v : Fin n) (rest : List (Fin n)) :
    worklistStackWords (v::rest) = worklistStackWords rest++[v.val] := by
  simp [worklistStackWords,List.reverse_cons]

private theorem worklistDegreeAt_release {n : ℕ} (st : Topological.State n) (v : Fin n) :
    worklistDegreeAt (releaseWorklistNeighbor st v) =
      Function.update (worklistDegreeAt st) v.val (worklistDegreeAt st v.val-1) := by
  funext i
  by_cases hi : i < n
  · let w : Fin n := ⟨i,hi⟩
    change worklistDegreeAt (releaseWorklistNeighbor st v) w.val =
      Function.update (worklistDegreeAt st) v.val (worklistDegreeAt st v.val-1) w.val
    rw [worklistDegreeAt_val,releaseWorklistNeighbor_degree]
    by_cases h : w=v
    · simp [h]
    · have hVal : w.val ≠ v.val := fun he => h (Fin.ext he)
      rw [ite_eq_right h,Function.update_of_ne hVal,worklistDegreeAt_val]
  · have hVal : i ≠ v.val := fun he => hi (he ▸ v.isLt)
    rw [Function.update_of_ne hVal]
    simp [worklistDegreeAt,hi]

private theorem worklistStackWords_release {n : ℕ} (st : Topological.State n) (v : Fin n) :
    worklistStackWords st.ready++releasedReadyWord (worklistDegreeAt st v.val) v.val =
      worklistStackWords (releaseWorklistNeighbor st v).ready := by
  rw [worklistDegreeAt_val,releaseWorklistNeighbor_ready]
  by_cases h : st.degree[v.val]-1=0
  · simp [releasedReadyWord,h,worklistStackWords_cons]
  · simp [releasedReadyWord,h]

/-- The native linked successor list performs exactly the model's degree
updates and appends its newly ready vertices in stack order. -/
theorem releaseSuccessors_refines {n : ℕ} (edges : List (Fin n × Fin n)) (u : Fin n)
    (st : Topological.State n) :
    let result := releaseSuccessors u.val (topologicalPairs edges) (worklistDegreeAt st)
    let after := (worklistSuccessors edges u).foldl releaseWorklistNeighbor st
    result.1 = worklistDegreeAt after ∧
      worklistStackWords st.ready++result.2 = worklistStackWords after.ready := by
  simp only [worklistSuccessors_eq]
  induction edges generalizing st with
  | nil => simp [topologicalPairs,releaseSuccessors]
  | cons e rest ih =>
    obtain ⟨a,b⟩ := e
    by_cases h : a=u
    · subst a
      simp only [topologicalPairs,List.map_cons,releaseSuccessors,ite_true,List.filterMap_cons,
        List.foldl_cons]
      rw [← worklistDegreeAt_release]
      obtain ⟨hDegree,hStack⟩ := ih (releaseWorklistNeighbor st b)
      refine ⟨hDegree,?_⟩
      rw [← List.append_assoc,worklistStackWords_release]
      exact hStack
    · have hVal : a.val ≠ u.val := fun he => h (Fin.ext he)
      simpa [topologicalPairs,releaseSuccessors,hVal,h] using ih st

theorem topologicalPairs_tail_count {n : ℕ} (edges : List (Fin n × Fin n)) (u : Fin n) :
    (topologicalPairs edges).countP (fun e => e.1 == u.val) = (worklistSuccessors edges u).length := by
  rw [worklistSuccessors_length]
  induction edges with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    change ((a.val,b.val)::topologicalPairs es).countP (fun e => e.1 == u.val) =
      ((a,b)::es).countP (fun e => e.1 == u)
    by_cases h : a=u
    · subst a
      simp [ih]
    · have hVal : a.val ≠ u.val := fun he => h (Fin.ext he)
      simp [h,hVal,ih]

theorem initial_degree_eq_topologicalTape {n : ℕ} (edges : List (Fin n × Fin n)) (v : Fin n) :
    topoDegree v.val (topologicalPairs edges) = worklistDegreeAt (initialWorklist edges) v.val := by
  rw [worklistDegreeAt_val,initialWorklist_degree]
  induction edges with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    change topoDegree v.val ((a.val,b.val)::topologicalPairs es) = ((a,b)::es).countP (fun e => e.2 == v)
    by_cases h : b=v
    · subst b
      simp [topoDegree] at ih ⊢
      exact ih
    · have hVal : b.val ≠ v.val := fun he => h (Fin.ext he)
      simp [topoDegree,h,hVal] at ih ⊢
      exact ih

@[simp] theorem worklistStackWords_length {n : ℕ} (xs : List (Fin n)) :
    (worklistStackWords xs).length = xs.length := by simp [worklistStackWords]

end GreedyShortcuts.ChainCoverFlow.SparseInput
