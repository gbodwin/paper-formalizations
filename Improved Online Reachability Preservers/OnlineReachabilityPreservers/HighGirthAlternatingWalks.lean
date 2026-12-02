import Mathlib.Tactic.Ring
import OnlineReachabilityPreservers.HighGirthEdgeExtension

/-! Short odd walks in a bipartite incidence graph with two degree caps. -/

namespace OnlineReachabilityPreservers

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Start with the neighbors and allow one further pair of steps at
each round. Each reachable endpoint appears once in the resulting set. -/
def shortOddWalkBall (start : V) : ℕ → Finset V
  | 0 => G.neighborFinset start
  | radius+1 => shortOddWalkBall start radius ∪
      (G.neighborFinset start).biUnion fun v =>
        (G.neighborFinset v).biUnion fun w => shortOddWalkBall w radius

theorem mem_shortOddWalkBall_of_walk {start target : V} {radius : ℕ}
    (walk : G.Walk start target) (odd : walk.length%2=1) (short : walk.length≤2*radius+1) :
    target ∈ shortOddWalkBall G start radius := by
  induction radius generalizing start target with
  | zero =>
    cases walk with
    | nil => simp at odd
    | cons edge rest =>
      cases rest with
      | nil => exact (G.mem_neighborFinset _ _).mpr edge
      | cons _ _ => simp [Walk.length_cons] at short
  | succ radius ih =>
    cases walk with
    | nil => simp at odd
    | @cons a b c edge rest =>
      cases rest with
      | nil =>
        exact mem_union_left _ (ih (.cons edge .nil) (by simp) (by simp))
      | @cons _ d _ next tail =>
        refine mem_union_right _ (mem_biUnion.mpr ⟨b,(G.mem_neighborFinset _ _).mpr edge,
          mem_biUnion.mpr ⟨d,(G.mem_neighborFinset _ _).mpr next,?_⟩⟩)
        simp only [Walk.length_cons] at odd short
        exact ih tail (by omega) (by omega)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem other_side_of_edge {side : V → Bool}
    (opposite : ∀ ⦃a b⦄, G.Adj a b → side a ≠ side b)
    {a b : V} (edge : G.Adj a b) : side b = !side a := by
  have apart := opposite edge
  cases h₁ : side a <;> cases h₂ : side b <;> simp_all

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem walk_length_mod_two_of_bipartition (side : V → Bool)
    (opposite : ∀ ⦃a b⦄, G.Adj a b → side a ≠ side b) {start target : V}
    (walk : G.Walk start target) :
    walk.length%2 = if side start = side target then 0 else 1 := by
  induction walk with
  | nil => simp
  | @cons a b c edge tail ih =>
    have next := other_side_of_edge G opposite edge
    cases h₁ : side a <;> cases h₂ : side b <;> cases h₃ : side c <;>
      simp_all only [Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
        ↓reduceIte, Walk.length_cons] <;> omega

/-- Along a two-step block, the degree factors use different parts.
The degree on the starting side controls the initial step. -/
theorem card_shortOddWalkBall_le_of_bipartition (side : V → Bool) (cap : Bool → ℕ)
    (opposite : ∀ ⦃a b⦄, G.Adj a b → side a ≠ side b)
    (enough : ∀ a, G.degree a ≤ cap (side a)) (start : V) (radius : ℕ) :
    (shortOddWalkBall G start radius).card ≤ cap (side start)*(cap false*cap true+1)^radius := by
  have neighborSize (a : V) : (G.neighborFinset a).card ≤ cap (side a) := by
    rw [G.card_neighborFinset_eq_degree]
    exact enough a
  induction radius generalizing start with
  | zero => simpa [shortOddWalkBall] using neighborSize start
  | succ radius ih =>
    let C := cap false*cap true+1
    let B := cap (side start)*C^radius
    let pairStep := (G.neighborFinset start).biUnion fun v =>
      (G.neighborFinset v).biUnion fun w => shortOddWalkBall G w radius
    have bounded : pairStep.card ≤ cap (side start)*(cap (!side start)*B) := by
      refine (Finset.card_biUnion_le_card_mul _ _ (cap (!side start)*B) ?_).trans ?_
      · intro v fromStart
        have vSide := other_side_of_edge G opposite ((G.mem_neighborFinset _ _).mp fromStart)
        refine (Finset.card_biUnion_le_card_mul _ _ B ?_).trans ?_
        · intro w fromV
          have wSide := other_side_of_edge G opposite ((G.mem_neighborFinset _ _).mp fromV)
          rw [vSide,Bool.not_not] at wSide
          simpa only [B,C,wSide] using ih w
        · exact Nat.mul_le_mul_right B (vSide ▸ neighborSize v)
      · exact Nat.mul_le_mul_right _ (neighborSize start)
    have count : cap (side start)*cap (!side start)=cap false*cap true := by
      cases side start <;> simp [Nat.mul_comm]
    change (shortOddWalkBall G start radius ∪ pairStep).card≤cap (side start)*C^(radius+1)
    calc
      _ ≤ (shortOddWalkBall G start radius).card+pairStep.card := card_union_le _ _
      _ ≤ B+cap (side start)*(cap (!side start)*B) := Nat.add_le_add (ih start) bounded
      _ = cap (side start)*C^(radius+1) := by
        rw [← Nat.mul_assoc (cap (side start)),count,pow_succ]
        dsimp only [B,C]
        ring

end OnlineReachabilityPreservers
