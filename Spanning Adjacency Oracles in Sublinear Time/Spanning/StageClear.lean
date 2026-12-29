import Spanning.StageLaw

namespace Spanning.Stage
open Finset Scan Multi Color Shuffle
variable {n l r j : ℕ} {I : Input n}

def Pass (I : Input n) (m : Mode) (l r j : ℕ) (p : Data n) :=
  Clear I.graph (orders I l p.1) m l r j (plan I r j p.2)

theorem alive (I : Input n) (lp : 0 < l) : (domain I l).Nonempty :=
  (batch_live I).product
    ((Fintype.piFinset_nonempty.mpr (fun _ => ⟨0,mem_range.mpr lp⟩)).product (batch_live I))

open Classical in
theorem all_ranks (I : Input n) (hn : 2 ≤ n) (lp : 0 < l) (m : Mode) (r : ℕ) :
    let j := 100*Nat.clog 2 n
    n^95*((domain I l).filter fun p => ¬Pass I m l r j p).card ≤ (domain I l).card := by
  intro j
  let Y := fun a => (Prepare.domain I l).filter fun p =>
    ¬ Clear I.graph (orders I l a) m l r j (plan I r j p)
  have t : ∀ a ∈ allTapes I, n^95*(Y a).card ≤ 1*(Prepare.domain I l).card := by
    intro a ha
    rw [one_mul]
    exact (plan_law I l r j).transfer (clear_bound hn lp m r (valid_order ha l))
  have u : n^95*(trials_bad (allTapes I) (Prepare.domain I l) ∅ Y).card ≤
      (0+1)*(domain I l).card := trials_bound (by simp) t
  rw [zero_add,one_mul] at u
  apply le_trans _ u
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro p hp
  obtain ⟨leg,no⟩ := mem_filter.mp hp
  by_contra h
  exact (trials_safe leg h).2 (mem_filter.mpr ⟨(mem_product.mp leg).2,no⟩)

def cost (I : Input n) (l j : ℕ) (w : Vertex n → ℕ) :=
  if volume I.graph ≤ n*l^2 then centerReads I.graph l j w else n*l

theorem time_ok {p : Data n} {m : Mode} (t : p ∈ domain I l) (jp : 0 < j)
    (ok : Pass I m l r j p) : timely I.graph l j (cost I l j p.2.1) := by
  have a := ((plan_law I l r j).safe _ (mem_product.mp t).2)
  have b := assigned_cost jp (mem_product.mp a).1 ok.2
  unfold timely cost
  unfold timely Scan.load at b
  split
  · rename_i h
    simpa only [ite_eq_left h,plan] using b
  · exact le_rfl

end Spanning.Stage
