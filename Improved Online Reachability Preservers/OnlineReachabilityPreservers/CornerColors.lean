import OnlineReachabilityPreservers.CornerBridge

/-! A single difference of colors selects a union of rectangles that
are disjoint on each side. Every bridge stays in a single rectangle. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Corner
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p d q : ℕ} {rows : Family n p} {S : Finset (Point n p)}

theorem constant [NeZero q] {f : Fin p → Fin q} {g : Fin n → Fin q} {c : Fin q}
    (same : ∀ e ∈ S, f e.1 - g e.2 = c)
    {b : Bridge (Before rows) d} (on : InSet S b) :
    (∀ x ∈ labels b, f x = f b.river) ∧ (∀ y ∈ vertices b, g y = g (b.vertex 0)) := by
  have link (i : Fin (d+1)) : g (b.vertex i.succ) = g (b.vertex i.castSucc) := by
    refine sub_right_inj.mp (show f (b.arc i) - g (b.vertex i.succ) = f (b.arc i) - g (b.vertex i.castSucc) from ?_)
    exact (same _ (on.2.2 i).2).trans (same _ (on.2.2 i).1).symm
  have all (i) : g (b.vertex i) = g (b.vertex 0) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (link i).trans ih
  constructor
  · intro x hx
    rcases mem_insert.mp hx with rfl|h
    · rfl
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    have hi : f (b.arc i) - g (b.vertex i.castSucc) = c := same _ (on.2.2 i).1
    rw [all] at hi
    exact sub_left_inj.mp (hi.trans (same _ on.1).symm)
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact all i

theorem corners {b : Bridge (Before rows) d} (j : Role) :
    (root j b).1 ∈ labels b ∧ (root j b).2 ∈ vertices b := by
  cases j <;> simp only [root,labels,vertices] <;>
    constructor <;> first
      | exact mem_insert_self ..
      | exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
      | exact mem_image_of_mem _ (mem_univ _)

end OnlineReachabilityPreservers.Comparison.Corner
