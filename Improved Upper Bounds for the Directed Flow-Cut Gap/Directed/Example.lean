import Directed.Solver
namespace Directed.Example
open Finset

def edge (x y : Fin 4) : Prop := x.val + 1 = y.val ∨ (x = 0 ∧ y = 3)
instance : DecidableRel edge := fun x y => by unfold edge; infer_instance
def wt (x : Fin 4) : ℚ := if x = 1 then 1/8 else if x = 2 then 1 else 0

def embed (x : Fin 3) : Fin 4 := if x = 0 then 0 else ⟨x.val+1, by omega⟩

/-- Contract 1, keeping directed edges and shortcutting each two-edge segment through 1. -/
def contract (x y : Fin 3) := edge (embed x) (embed y) ∨ edge (embed x) 1 ∧ edge 1 (embed y)
instance : DecidableRel contract := fun x y => by unfold contract; infer_instance
def wt' (x : Fin 3) : ℚ := min (2 * wt (embed x)) 1

set_option maxRecDepth 4000 in
theorem contraction : (∀ x y, contract x y ↔ x < y) ∧
    edge 0 1 ∧ edge 1 2 ∧ wt 1 = 1 / (2 * (Fintype.card (Fin 4) : ℚ)) := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem far_original : Far edge wt 1 3  := by
  intro S hs
  have h₂ : (2 : Fin 4) ∈ S := by
    cases hs with
    | edge e => exact absurd e (by decide)
    | step e hv _ =>
      have h : ∀ x, edge 1 x → x = 2 := by decide
      exact (h _ e) ▸ hv
  have h0 : ∀ x, 0 ≤ wt x := by intro x; unfold wt; split_ifs <;> norm_num
  exact (show (1 : ℚ) ≤ wt 2 by norm_num [wt]).trans (single_le_sum (fun x _ => h0 x) h₂)

theorem original_requires_two {X : Finset (Fin 4)} (h : Cuts edge wt X) : 2 ∈ X := by
  obtain ⟨x, hx, he⟩ := h 1 3 far_original {2}
    (.step (v := 2) (by decide) (by simp) (.edge (by decide)))
  exact (mem_singleton.mp hx) ▸ he

theorem projected_empty_fails : ¬ Cuts edge wt ∅ :=
  fun h => notMem_empty _ (original_requires_two h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem contracted_optimal : (∅ : Finset (Fin 3)) ∈ solve contract (fun _ => 1) wt' := by
  rw [solve_spec]
  constructor
  · intro a b hf S hs
    have hab : a ≤ b := by
      clear hf
      induction hs with
      | refl => exact le_rfl
      | edge e => exact ((contraction.1 _ _).mp e).le
      | step e _ _ ih => exact le_trans ((contraction.1 _ _).mp e).le ih
    have k : Can contract ∅ a b := by
      rcases hab.eq_or_lt with rfl | lt
      · exact .refl _
      · exact .edge ((contraction.1 _ _).mpr lt)
    exact (one_pos.not_ge (by simpa only [sum_empty] using hf _ k : (1 : ℚ) ≤ 0)).elim
  · intro Y _
    rw [sum_empty]
    exact sum_nonneg fun _ _ => zero_le_one

end Directed.Example
