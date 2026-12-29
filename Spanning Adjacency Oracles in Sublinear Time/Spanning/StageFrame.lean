import Spanning.StageTable
import Spanning.DictPrep

namespace Spanning.Stage
open Finset Scan Multi Color GeneralRead
variable {n l r j δ : ℕ} {I : Input n} {m : Mode} {p : Data n}

theorem logical_ready (leg : p ∈ domain I l) (ok : Pass I m l r j p) (v : Vertex n)
    (big : l ≤ deg I.graph v) :
    (logical m r j leg).assigned v = true :=
  scan_ready (order_full (valid_order (mem_product.mp leg).1 l))
    ((plan_law I l r j).safe _ (mem_product.mp leg).2) ok.1 v big

theorem logical_budget (leg : p ∈ domain I l) (ok : Pass I m l r j p)
    (jp : 0 < j) (le : l ≤ n) (lo : δ ≤ 2*l) :
    (r*power m δ)*((logical m r j leg).output l).card ≤ budget m n δ r j := by
  have c := how_many ((plan_law I l r j).safe _ (mem_product.mp leg).2) ok.1 jp le
  have h := logical_size leg ok
  cases m with
  | three =>
    simp only [boxes,card_product,card_univ,Fintype.card_fin] at h
    exact three_scale lo c h
  | five =>
    simp only [boxes,card_product] at h
    exact five_scale lo c h

def finish (I : Input n) (m : Mode) (l r j : ℕ) (a : Names n) (t : OrderTape n) : Layer n :=
  let active := fun v => (a v).isSome
  let c := fun v => (a v).getD v
  ⟨(Prepare.assemble m c (keep I (2*r*j) t active)).val,active,2*l⟩

noncomputable def frame (I : Input n) (m : Mode) (l r j : ℕ) (p : Data n) :=
  finish I m l r j (assign I l j p.1 p.2.1) p.2.2

theorem frame_ok (leg : p ∈ domain I l) (ok : Pass I m l r j p) (le : l ≤ n) :
    let a := frame I m l r j p
    Valid a ∧ ∀ u v, (atLayer m a u v (min (deg I.graph u) (deg I.graph v))).val =
      (logical m r j leg).accepts (deg I.graph) l (key u v) := by
  have g := (mem_product.mp (mem_product.mp leg).2)
  have b := assign_eq (mem_product.mp leg).1 g.1 ok.2
  let t := logical m r j leg
  have h := Prepare.assemble_ok I.simple t.covered m _ (keep_legal I (2*r*j) g.2 t.assigned)
  obtain ⟨saved,dict⟩ := h.2.1 _ rfl
  rw [frame,b]
  exact ⟨⟨saved,dict,Nat.mul_le_mul_left _ le⟩,Prepare.layer_test (t := t) h.1 l _⟩

end Spanning.Stage
