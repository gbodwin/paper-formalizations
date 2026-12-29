import Spanning.WordIssued
import Spanning.WordFill

namespace Spanning.Stage.Word
open Multi Scan GeneralRead Finset Memory.CPU
variable {n r : ℕ} {I : Input n} {m : Mode} {hn : 2 ≤ n} {z : Seeds I m r}
    {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {D s b u t : K}

noncomputable def execute (I : Input n) (hn : 2 ≤ n) (m : Mode) (r : ℕ)
    (z : Seeds I m r) : Memory.CPU.Task (Option (Code n)) := do
  let h ← measured I m
  let small ← shortcutTest h m
  if small then pure none
  else
    let a ← collect (fun i => call I m (scale_pos hn i) r (rounds n) (z i))
      (schedule I hn m (fun _ => false))
    pure (some ⟨h.degrees,h.cut,a⟩)

theorem execute_refines (I : Input n) (hn : 2 ≤ n) (m : Mode) (r : ℕ) (z : Seeds I m r) :
    (execute I hn m r z).val = (issued I hn m r z).val ∧
    (execute I hn m r z).steps ≤ (issued I hn m r z).steps := by
  let f := fun i : Indices I m => call I m (scale_pos hn i) r (rounds n) (z i)
  let g := task I hn m r z
  have eq (i) : (f i).val = (g i).val ∧ (f i).steps ≤ (g i).steps :=
    call_spec I m (scale_pos hn i) r (rounds n) (z i)
  have pair (xs : List (Indices I m)) :
      (collect f xs).val = (collect g xs).val ∧ (collect f xs).steps ≤ (collect g xs).steps := by
    simp only [(collect_exact ..).1,(collect_exact ..).2,fun i => (eq i).1]
    refine ⟨trivial,?_⟩
    induction xs with
    | nil => exact le_rfl
    | cons i xs ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (Nat.add_le_add_right (eq i).2 _) ih
  obtain ⟨e,a⟩ := pair (schedule I hn m (fun _ => false))
  unfold f g at e a
  simp only [execute,issued,visit,seq_val,seq_steps]
  split
  · exact ⟨rfl,le_rfl⟩
  · simp only [seq_val,seq_steps,ret_val,ret_steps,e]
    exact ⟨trivial,by omega⟩

theorem execute_bound (sp : 0 ≤ s) (root : s^2 = D) (avg : (volume I.graph:K) = n*D)
    (rt : (r:K) ≤ t) (ok : Success I hn m r z) :
    let v := execute I hn m r z
    (∃ H, Checks m I v.val H ∧ property I.graph hn m r H) ∧
      (v.steps:K) ≤ runtime n D (cutoff I hn m) s t := by
  obtain ⟨a,time⟩ := issued_bound sp root avg rt ok
  obtain ⟨e,b⟩ := execute_refines I hn m r z
  exact ⟨by rwa [e],(Nat.cast_le.mpr b).trans time⟩

variable [FloorSemiring K]

noncomputable def dispatch (I : Input n) (hn : 2 ≤ n) (T : K) (x : RandomPair I T) :
    Memory.CPU.Task (Option (Code n)) := do
  let yes ← Screen.vote I x.1
  if yes then execute I hn .five 1 x.2 else pure none

omit [IsStrictOrderedRing K] in
theorem dispatch_refines (I : Input n) (hn : 2 ≤ n) (T : K) (x : RandomPair I T) :
    (dispatch I hn T x).val = (online I hn T x).val ∧
    (dispatch I hn T x).steps ≤ (online I hn T x).steps := by
  simp only [dispatch,online,seq_val,seq_steps]
  split
  · obtain ⟨a,c⟩ := execute_refines I hn .five 1 x.2
    exact ⟨a,Nat.add_le_add_left c _⟩
  · exact ⟨rfl,le_rfl⟩

theorem measured_five (I : Input n) (hn : 2 ≤ n) (sp : 0 ≤ s) (root : s^2 = D)
    (avg : (volume I.graph:K) = n*D) (rp : 0 < u) (ru : u ≤ 1)
    (nr : 1 ≤ (n:K)*u) (bp : 1 ≤ b) (be : b^3 = n) :
    let δ := realCut I hn b
    let a := min (D/δ) s
    let T := max b (1/u)
    ∃ i j : ℕ, Fintype.card (Screen.Tape n T) = 2^i ∧ Fintype.card (Second I) = 2^j ∧
      rare (n^91) (fun x : RandomPair I T =>
        (spent I T x i j:K) ≤ budget n a u ∧
        Outcome .five I (budget n a u) (sizeFive n δ u) (dispatch I hn T x)) := by
  intro δ a T
  obtain ⟨i,j,c,g,w⟩ := online_result I hn sp root avg rp ru nr bp be
  refine ⟨i,j,c,g,w.weaken ?_⟩
  intro x ok
  obtain ⟨e,t⟩ := dispatch_refines I hn T x
  refine ⟨ok.1,(Nat.cast_le.mpr t).trans ok.2.1,?_⟩
  rw [e]
  exact ok.2.2

end Spanning.Stage.Word
