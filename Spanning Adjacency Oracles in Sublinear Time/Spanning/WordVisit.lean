import Spanning.WordHeader

namespace Spanning.Stage.Word
open Finset Multi Color Scan Memory.CPU GeneralRead
variable {n r : ℕ} {I : Input n} {m : Mode} {hn : 2 ≤ n} {z : Seeds I m r}

def shortcutTest (h : Header n) (m : Mode) : Memory.CPU.Task Bool := do
  let x ← times h.total h.total
  let y ← times n n
  let w ← times y n
  let a ← lt x w
  jump
  test (match m with | .three => a | .five => false)

theorem test_exact (h : Header n) (m : Mode) :
    (shortcutTest h m).val = occurs h m ∧ (shortcutTest h m).steps = 6 := by
  cases m <;> simp [shortcutTest,times,lt,jump,test,occurs,pow_succ]

/-- Append a present layer by a constant-size cons of its handle.
The orchestration counts the loop, tag branch, and handle write even
for failed layers. Layer calls are charged by Stage.task. -/
def emit (x : Option (Layer n)) (xs : List (Layer n)) : Memory.CPU.Task (List (Layer n)) :=
  ⟨match x with | none => xs | some y => y::xs,1⟩

def collect {A : Type} (f : A → Memory.CPU.Task (Option (Layer n))) : List A → Memory.CPU.Task (List (Layer n))
  | [] => pure []
  | i::xs => do
    let y ← f i
    let a ← collect f xs
    iterate
    jump
    emit y a

theorem collect_exact {A : Type} (f : A → Memory.CPU.Task (Option (Layer n))) (xs : List A) :
    (collect f xs).val = xs.filterMap (fun i => (f i).val) ∧
    (collect f xs).steps = (xs.map fun i => (f i).steps+5).sum := by
  induction xs with
  | nil => simp [collect]
  | cons i xs ih =>
    simp only [collect,seq_val,seq_steps,emit,iterate,jump,ih.1,ih.2,
      List.filterMap_cons,List.map_cons,List.sum_cons]
    exact ⟨by cases (f i).val <;> rfl,by omega⟩

/-- Any fixed ordering of the occupied labels is allowed. -/
noncomputable def visit (I : Input n) (hn : 2 ≤ n) (m : Mode) (r : ℕ)
    (z : Seeds I m r) (xs : List (Indices I m)) : Memory.CPU.Task (Option (Code n)) := do
  let h ← measured I m
  let small ← shortcutTest h m
  if small then pure none
  else
    let a ← collect (task I hn m r z) xs
    pure (some ⟨h.degrees,h.cut,a⟩)

theorem visit_exact (I : Input n) (hn : 2 ≤ n) (m : Mode) (r : ℕ) (z : Seeds I m r) :
    let t := visit I hn m r z univ.toList
    t.val = (loop I hn m r z).val ∧ t.steps ≤ (loop I hn m r z).steps := by
  have a : (measured I m).val = (setup I hn m).val := (header_trace I hn m).1
  have b : (measured I m).steps ≤ (setup I hn m).steps := (header_trace I hn m).2
  have c := collect_exact (task I hn m r z) univ.toList
  rw [list_sum] at c
  have e : (∑ i, ((task I hn m r z i).steps+5)) ≤ ∑ i, ((task I hn m r z i).steps+14) :=
    sum_le_sum (fun _ _ => by omega)
  simp only [visit,seq_val,seq_steps,a,(test_exact ..).1,(test_exact ..).2,loop]
  split <;> simp only [ret_steps,ret_val,seq_steps,seq_val,c.1,c.2] <;> exact ⟨trivial,by omega⟩

theorem order_free (I : Input n) (hn : 2 ≤ n) (m : Mode) (r : ℕ)
    (z : Seeds I m r) (xs : List (Indices I m)) (perm : xs.Perm univ.toList)
    (u v : Vertex n) :
    (visit I hn m r z xs).steps = (visit I hn m r z univ.toList).steps ∧
    (full m (visit I hn m r z xs).val I u v).val =
      (full m (visit I hn m r z univ.toList).val I u v).val := by
  let f := task I hn m r z
  have cost := (perm.map fun i => (f i).steps+5).sum_eq
  have layers := perm.filterMap (fun i => (f i).val)
  have eq (d : ℕ) :
      (every m u v d (collect f xs).val).val =
      (every m u v d (collect f univ.toList).val).val := by
    rw [Bool.eq_iff_iff,some_layer,some_layer,(collect_exact ..).1,(collect_exact ..).1]
    exact exists_congr fun i => and_congr layers.mem_iff Iff.rfl
  unfold f at cost eq
  simp only [visit,seq_val,seq_steps]
  split
  · exact ⟨rfl,rfl⟩
  · constructor
    · simp only [seq_steps,ret_steps,(collect_exact ..).2,cost]
    · simp only [seq_val,ret_val,GeneralRead.full,edgeOnly,GeneralRead.query,eq]

theorem visit_bound {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {d s t : K} (sp : 0 ≤ s) (root : s^2 = d) (avg : (volume I.graph:K) = n*d)
    (rt : (r:K) ≤ t) (ok : Success I hn m r z) :
    let v := visit I hn m r z univ.toList
    (∃ H, Checks m I v.val H ∧ property I.graph hn m r H) ∧
      (v.steps:K) ≤ runtime n d (cutoff I hn m) s t := by
  obtain ⟨a,b⟩ := visit_exact I hn m r z
  exact ⟨a.symm ▸ loop_graph ok,(Nat.cast_le.mpr b).trans (loop_time sp root avg rt ok)⟩

end Spanning.Stage.Word
