import OnlineReachabilityPreservers.SeparatorCut

/-! Distances between incidences. One step keeps either the path index
or the vertex, and every intermediate pair must be an actual incidence. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator
open Finset
variable {n p d l : ℕ} {E : Finset (Fin p × Fin n)} {x y z : Fin p × Fin n}

def Touch (x y : Fin p × Fin n) : Prop := x.1 = y.1 ∨ x.2 = y.2

inductive Walk (E : Finset (Fin p × Fin n)) : ℕ → Fin p × Fin n → Fin p × Fin n → Prop
  | stay {x : Fin p × Fin n} (on : x ∈ E) : Walk E 0 x x
  | next {d : ℕ} {x y z : Fin p × Fin n} (w : Walk E d x y) (touch : Touch y z) (on : z ∈ E) : Walk E (d+1) x z

theorem Walk.ends (w : Walk E d x y) : y ∈ E := by cases w <;> assumption

theorem Walk.append (a : Walk E d x y) (b : Walk E l y z) : Walk E (d+l) x z := by
  induction b with
  | stay => exact a
  | next w xy on ih => exact .next (ih a) xy on

theorem Walk.reverse (w : Walk E d x y) : Walk E d y x := by
  induction w with
  | stay h => exact .stay h
  | @next j a b c path touch on ih =>
    rw [Nat.add_comm]
    have back : Touch c b := touch.imp Eq.symm Eq.symm
    exact Walk.append (.next (.stay on) back path.ends) ih

theorem Walk.extend (w : Walk E d x y) (le : d ≤ l) : Walk E l x y := by
  induction l, le using Nat.le_induction with
  | base => exact w
  | succ l le ih => exact .next ih (.inl rfl) ih.ends

open scoped Classical
noncomputable def ball (E : Finset (Fin p × Fin n)) (x : Fin p × Fin n) (d : ℕ) :=
  E.filter fun y => Walk E d x y

theorem mem_ball : y ∈ ball E x d ↔ Walk E d x y :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨h.ends,h⟩⟩

theorem ball_le (E : Finset (Fin p × Fin n)) (x : Fin p × Fin n) :
    Monotone (fun d => (ball E x d).card) := by
  intro d l le
  exact card_le_card (fun _ on => mem_ball.mpr ((mem_ball.mp on).extend le))

theorem ball_step (on : y ∈ E)
    (hit : y.2 ∈ (ball E x d).image Prod.snd ∨ y.1 ∈ (ball E x d).image Prod.fst) :
    y ∈ ball E x (d+1) := by
  rcases hit with a|a
  · obtain ⟨z,h,e⟩ := mem_image.mp a
    exact mem_ball.mpr (.next (mem_ball.mp h) (.inr e) on)
  obtain ⟨z,h,e⟩ := mem_image.mp a
  exact mem_ball.mpr (.next (mem_ball.mp h) (.inl e) on)

end OnlineReachabilityPreservers.Comparison.Separator
