import ReachabilityPreservers.ShortScale
namespace ReachabilityPreservers.Short
open Finset FM

structure LP (I J : Type*) where
  a : J → I → ℤ
  b : J → ℤ
  c : I → ℤ

namespace LP
variable {I J : Type*} [Fintype I] [Fintype J]

def slack (L : LP I J) (j : J) (x : I → ℚ) := val (L.a j) x + L.b j
def feasible (L : LP I J) (x : I → ℚ) := ∀ j, 0 ≤ L.slack j x

def witness (L : LP I J) (x : I → ℚ) (z : J → ℚ) (v : ℚ) :=
  L.feasible x ∧ (∀ j, 0 ≤ z j) ∧ (∀ i, val (fun j => L.a j i) z = L.c i) ∧
    val L.c x = v ∧ val L.b z + v = 0

def verify (L : LP I J) (x : I → ℚ) (z : J → ℚ) (v : ℚ) : Bool :=
  decide ((∀ j, 0 ≤ L.slack j x) ∧ (∀ j, 0 ≤ z j) ∧
    (∀ i, val (fun j => L.a j i) z = L.c i) ∧ val L.c x = v ∧ val L.b z + v = 0)

variable {L : LP I J} {x : I → ℚ} {z : J → ℚ} {v : ℚ}

theorem check : L.verify x z v = true ↔ L.witness x z v := by
  simp only [verify,decide_eq_true_eq,witness,feasible]

theorem expand (L : LP I J) (z : J → ℚ) (y : I → ℚ) :
    ∑ j, z j * L.slack j y =
      (∑ i, val (fun j => L.a j i) z * y i) + val L.b z := by
  simp only [slack,val,mul_add,mul_sum,sum_mul,sum_add_distrib]
  congr 1
  · rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · exact sum_congr rfl fun _ _ => mul_comm _ _

theorem sound (h : L.verify x z v = true) :
    L.feasible x ∧ val L.c x = v ∧ ∀ y, L.feasible y → v ≤ val L.c y := by
  obtain ⟨u,p,g,e,l⟩ := check.mp h
  refine ⟨u,e,fun y f => ?_⟩
  have w := sum_nonneg (s := univ) (fun j _ => mul_nonneg (p j) (f j))
  rw [expand] at w
  simp only [g] at w
  change 0 ≤ val L.c y + val L.b z at w
  linarith

open scoped Classical in
omit [Fintype I] in
theorem weights {rows : J → Expr I} {m : ℚ} {f : Expr I}
    (h : Mix (univ.image rows) m f) :
    ∃ w : J → ℚ, (∀ j, 0 ≤ w j) ∧ ∀ y, ∑ j, w j * rows j y = f y := by
  classical
  induction h with
  | nil => exact ⟨0,by simp,by simp⟩
  | row _ r =>
    obtain ⟨a,_,rfl⟩ := mem_image.mp r
    exact ⟨fun j => if a=j then 1 else 0,fun j => by dsimp;split <;> simp,
      fun y => by simp [ite_mul]⟩
  | add _ _ i j =>
    obtain ⟨a,u,e⟩ := i
    obtain ⟨b,w,k⟩ := j
    exact ⟨fun t => a t+b t,fun t => add_nonneg (u t) (w t),
      fun y => by simp only [add_mul,sum_add_distrib,e,k]⟩
  | mul c p _ ih =>
    obtain ⟨a,u,e⟩ := ih
    exact ⟨fun t => c*a t,fun t => mul_nonneg p (u t),
      fun y => by simp only [mul_assoc,← mul_sum,e]⟩

omit [Fintype J] in
theorem linear (a : I → ℤ) : Aff (val a) :=
  sigma _ _ fun i _ => (coord i).times _

theorem complete (yes : ∃ y, L.feasible y) (nn : ∀ y, L.feasible y → 0 ≤ val L.c y) :
    ∃ x z v, L.witness x z v := by
  classical
  let s := univ.image L.slack
  have eq (y) : Sat s y ↔ L.feasible y := by simp [s,Sat,feasible]
  have af : ∀ f ∈ s, Aff f := by
    intro f h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact (linear _).plus (const _)
  obtain ⟨x,_,p,g⟩ := strong af (linear L.c) (by simpa only [eq] using yes)
    (fun y u => nn y ((eq _).mp u))
  obtain ⟨z,u,k⟩ := weights g
  simp only [expand] at k
  have a := k 0
  simp [val] at a
  refine ⟨x,z,_,(eq _).mp p,u,fun i => ?_,rfl,?_⟩
  · have f := k (fun j => if i=j then 1 else 0)
    simp [val,mul_ite] at f
    unfold val
    linarith
  · unfold val; linarith
end LP
end ReachabilityPreservers.Short
