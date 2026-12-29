import Spanning.StageGraph
import Spanning.StageBase
import Spanning.StagePrice

namespace Spanning.Stage
open Multi Color Scan GeneralRead Finset
variable {n r : ℕ} {I : Input n} {m : Mode} {hn : 2 ≤ n} {s : Seeds I m r}
  {T : Indices I m → Table I.graph m} {a : Indices I m → Layer n} {x : Indices I m → ℕ}

def occurs (h : Header n) (m : Mode) : Bool :=
  match m with
  | .three => decide (h.total^2 < n^3)
  | .five => false

theorem occurs_iff (I : Input n) (hn : 2 ≤ n) (m : Mode) :
    occurs (setup I hn m).val m = true ↔ shortcut I.graph m := by
  rw [(setup_ok I hn m).1]
  cases m <;> simp [occurs,shortcut,early]

/-- Evaluate each occupied scale once and append its optional result.
A missing frame is skipped. A failed seed is included in the probability
bound regardless of the quality of the remaining frames. -/
noncomputable def loop (I : Input n) (hn : 2 ≤ n) (m : Mode) (r : ℕ) (s : Seeds I m r) :
    Memory.CPU.Task (Option (GeneralRead.Code n)) :=
  let h := setup I hn m
  let q := task I hn m r s
  let out := univ.toList.filterMap fun i => (q i).val
  if occurs h.val m then ⟨none,h.steps+9⟩
  else ⟨some ⟨h.val.degrees,h.val.cut,out⟩,
    h.steps+9+∑ i, ((q i).steps+14)⟩

theorem loop_exact (v : ∀ i, Verifies I hn m r s i (T i) (a i) (x i))
    (no : ¬shortcut I.graph m) :
    (loop I hn m r s).val = some (compiled I hn m a) := by
  have b := (occurs_iff I hn m).not.mpr no
  have q : (fun i => (task I hn m r s i).val) = fun i => some (a i) :=
    funext fun i => (v i).1
  have e : (univ : Finset (Indices I m)).toList.filterMap (fun i => some (a i)) =
      univ.toList.map a := by
    induction (univ : Finset (Indices I m)).toList with
    | nil => rfl
    | cons i is ih => simp only [List.filterMap_cons,List.map_cons,ih]
  simp only [loop,ite_eq_right b,q,e]
  have h : (setup I hn m).val.degrees = I.degree := rfl
  rw [h,show (setup I hn m).val.cut = cutoff I hn m by rw [(setup_ok I hn m).1]]
  rfl

theorem loop_graph (ok : Success I hn m r s) :
    ∃ H, Checks m I (loop I hn m r s).val H ∧ property I.graph hn m r H := by
  by_cases h : shortcut I.graph m
  · have e : (loop I hn m r s).val = none := by
      simp only [loop,(occurs_iff I hn m).mpr h,ite_true]
    rw [e]
    refine ⟨I.graph,verified _ _ _ _ (by simp) ?_,?_⟩
    · intro u w
      change (I.adj u w && true) = true ↔ _
      simp [Input.adj]
    · obtain ⟨rfl,early⟩ := h
      have t := return_all hn early r
      exact ⟨t.1,t.2.trans (Nat.le_add_right ..)⟩
  · obtain ⟨T,a,x,v⟩ := certificates ok
    rw [loop_exact v h]
    exact ⟨_,query_all v,size_all v⟩

end Spanning.Stage
