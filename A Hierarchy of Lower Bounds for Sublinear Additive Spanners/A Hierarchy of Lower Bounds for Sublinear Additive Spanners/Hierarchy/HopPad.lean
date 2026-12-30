import Hierarchy.HopMetric
import Hierarchy.Padding
set_option autoImplicit false
namespace Hierarchy.Hop.Weighted
open Pad
open scoped Classical
noncomputable section
variable {V W : Type} [Nonempty V] (G : Weighted V) (i : V ↪ W)

def pad : Weighted W where
  edge a b := i (back i a) = a ∧ i (back i b) = b ∧ G.edge (back i a) (back i b)
  level a := G.level (back i a)
  up _ _ e := G.up _ _ e.2.2

theorem pull {x y : W} {n : ℕ} (p : (G.pad i).Path x y n) :
    G.Path (back i x) (back i y) n := by
  induction p with
  | nil => exact .nil _
  | up e => exact .up e.2.2
  | down e => exact .down e.2.2
  | join _ _ ih jh => exact .join ih jh

theorem lift {x y : V} {n : ℕ} (p : G.Path x y n) :
    (G.pad i).Path (i x) (i y) n := by
  induction p with
  | nil => exact .nil _
  | up e => exact .up (by simp [pad,e])
  | @down x y e =>
    rw [show G.level y-G.level x = (G.pad i).level (i y)-(G.pad i).level (i x) by simp [pad]]
    exact .down (by simp [pad,e])
  | join _ _ ih jh => exact .join ih jh

theorem lift_min {x y : V} {n : ℕ} (p : G.Shortest x y n) :
    (G.pad i).Shortest (i x) (i y) n := by
  refine ⟨G.lift i p.1,fun m h => ?_⟩
  have w : G.Path x y m := by simpa using G.pull i h
  simpa [cost,pad] using p.2 m w

theorem endpoint {x y : W} {n : ℕ} (p : (G.pad i).Path x y n) :
    x = y ∨ (i (back i x) = x ∧ i (back i y) = y) := by
  induction p with
  | nil => exact Or.inl rfl
  | up e => exact Or.inr ⟨e.1,e.2.1⟩
  | down e => exact Or.inr ⟨e.2.1,e.1⟩
  | join _ _ ih jh =>
    rcases ih with rfl|⟨a,_⟩ <;> rcases jh with rfl|⟨_,b⟩ <;> simp_all

theorem pull_min {x y : W} {n : ℕ} (p : (G.pad i).Shortest x y n) :
    G.Shortest (back i x) (back i y) n := by
  refine ⟨G.pull i p.1,fun m w => ?_⟩
  have u := G.lift i w
  rcases G.endpoint i p.1 with rfl|⟨a,b⟩
  · have e := p.2 _ (.nil _)
    unfold cost at e ⊢
    omega
  · rw [a,b] at u
    exact p.2 m u

theorem shrink {H : Finset (W × W)} {β : ℕ} {ε : ℝ} (h : (G.pad i).Hopset H β ε) :
    ∃ E : Finset (V × V), E.card ≤ H.card ∧ G.Hopset E β ε := by
  let f := Prod.map (back i) (back i)
  let E := H.image f
  have project : ∀ {x y n m}, (G.pad i).Hops H x y n m →
      G.Hops E (back i x) (back i y) n m := by
    intro x y n m w
    induction w with
    | nil => exact .nil _
    | up e => exact .up e.2.2
    | down e => exact .down e.2.2
    | hop e p =>
      apply Hops.hop _ (G.pull_min i p)
      rcases e with e|e
      · exact Or.inl (Finset.mem_image_of_mem f e)
      · exact Or.inr (Finset.mem_image_of_mem f e)
    | join _ _ ih jh => exact .join ih jh
  refine ⟨E,Finset.card_image_le,?_⟩
  intro x y n hn
  obtain ⟨a,b,w,l,hc⟩ := h _ _ _ (G.lift_min i hn)
  exact ⟨a,b,by simpa using project w,l,by simpa [cost,pad] using hc⟩
end
end Hierarchy.Hop.Weighted
