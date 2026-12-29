import Spanning.LayerAny
import Spanning.StageFirst
import Spanning.StageClear

namespace Spanning.Stage
open Scan Multi Color Finset Shuffle
variable {n l r j : ℕ} {I : Input n} {m : Mode} {p : Data n}

def keep (I : Input n) (k : ℕ) (t : OrderTape n) (active : Vertex n → Bool) :=
  (ordered I k t).filter fun e => active e.1 && active e.2

theorem keep_sub (I : Input n) (k : ℕ) (t : OrderTape n) (a : Vertex n → Bool) :
    keptStream (batch I k t) a ⊆ keep I k t a := by
  intro e h
  obtain ⟨s,b⟩ := List.mem_filter.mp h
  exact List.mem_filter.mpr ⟨Prepare.enumerated I k t s,b⟩

theorem keep_legal (I : Input n) (k : ℕ) {t : OrderTape n} (ht : t ∈ allTapes I)
    (a : Vertex n → Bool) : ∀ e ∈ keep I k t a, Link I.graph e.1 e.2 :=
  fun e h => ordered_ok (Fintype.mem_piFinset.mp ht) k e (List.mem_filter.mp h).1

noncomputable def reference (I : Input n) (m : Mode) (l r j : ℕ) (p : Data n) :=
  Scan.single I.graph (orders I l p.1) m l r j (plan I r j p.2)

noncomputable def logical (m : Mode) (r j : ℕ) (leg : p ∈ domain I l) : Table I.graph m :=
  let t := reference I m l r j p
  let e := keep I (2*r*j) p.2.2 t.assigned
  let a := (mem_product.mp (mem_product.mp leg).2).2
  ⟨t.c,t.assigned,t.covered,build I.graph m t.c e,
    build_ok _ _ _ _ (keep_legal I _ a t.assigned)⟩

theorem logical_size (leg : p ∈ domain I l) (ok : Pass I m l r j p) :
    let A := chosen (excluded l j) p.2.1
    r*((logical m r j leg).output l).card ≤ r*(n+(boxes m A).card)+(boxes m A).card*l := by
  let t := reference I m l r j p
  have a := (plan_law I l r j).safe _ (mem_product.mp leg).2
  have h := trials_safe a ok.1
  refine Prepare.layer_bound (w := batch I (2*r*j) p.2.2)
    (es := keep I (2*r*j) p.2.2 t.assigned) I.simple _ (fun _ e => selectedAt e) rfl (keep_sub ..) ?_ ?_
  · exact fun _ e => Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp e).2
  · classical
    exact Classical.byContradiction fun no => h.2 (mem_filter.mpr ⟨(mem_product.mp a).2,no⟩)

end Spanning.Stage
