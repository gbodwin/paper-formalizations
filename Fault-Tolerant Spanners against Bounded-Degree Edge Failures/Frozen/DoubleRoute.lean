prelude
import ProductER
namespace WalkMix
open LocalGraph JointCover Fabric Mixing
variable {n B d D Q t q : Nat} {f : State n}

theorem double_route (hn : 0 < n) (r : Regular f d D) (s : Scale f B)
    (h : Enough f B t Q) : RoutesAll f (2*D) t (2*Q) := by
  let K := (Q*n)*(B^t*(2*t)) / d
  have bd : K*(2*D)+K*(2*D) ≤ allowance n t (2*Q) * (tickets n (B^t)).length := by
    rw [ticket_count,← Nat.two_mul]
    calc
      _ ≤ 2*(K*(2*(16*d))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ r.ratio))
      _ = (2*2*16)*(K*d) := by ac_rfl
      _ ≤ (2*2*16)*((Q*n)*(B^t*(2*t))) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ = 64*(2*Q)*t*(n*B^t) := by rw [show 64=2*16*2 by decide]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  intro A _ virt ds hnd hd
  exact exists_route (supply hn r s h) mem hnd hd bd (by unfold allowance cap bits; omega)
    (Nat.le_add_right _ _) (LocalGraph.cost f)

def merged (f g : State n) := fun e => f e || g e

theorem degrees (f g : State n) (x : V n) :
    deg f x ≤ deg (merged f g) x ∧ deg (merged f g) x ≤ deg f x + deg g x := by
  have step (l : List (V n)) :
      (l.filter (LocalGraph.unit x · f)).length ≤ (l.filter (LocalGraph.unit x · (merged f g))).length ∧
      (l.filter (LocalGraph.unit x · (merged f g))).length ≤
        (l.filter (LocalGraph.unit x · f)).length + (l.filter (LocalGraph.unit x · g)).length := by
    induction l with
    | nil => simp
    | cons y ys ih =>
      cases h : f (key x y) <;> cases k : g (key x y) <;>
        simp only [List.filter_cons,LocalGraph.unit,merged,h,k,Bool.false_or,Bool.true_or,
          Bool.false_eq_true,↓reduceIte,List.length_cons] at * <;> omega
  exact step (LocalGraph.row x)

theorem combine_route (hn : 0 < n) (g : State n)
    (r : Regular f d D) (s : Scale f B) (h : Enough f B t Q) :
    RoutesAll (merged f g) (2*D) t (2*Q) := by
  intro A i virt ds nd hd
  obtain ⟨p,hp,he⟩ := double_route hn r s h A virt ds nd hd
  refine ⟨p,fun a ha => ⟨(hp a ha).1,(hp a ha).2.1,?_⟩,he⟩
  intro e h
  obtain ⟨h₁,h₂⟩ := List.mem_filter.mp ((hp a ha).2.2 e h)
  apply List.mem_filter.mpr
  simp [h₁,merged,(Bool.and_eq_true _ _).mp h₂ |>.1,(Bool.and_eq_true _ _).mp h₂ |>.2]
end WalkMix
