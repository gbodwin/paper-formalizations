import OnlineReachabilityPreservers.GroveForest

/-! Costs are measured in twenty-fourths of an incidence. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Glade
open Finset Equiv Grove
variable {V : Type*} [Fintype V] [LinearOrder V]

def Pays (F : Finset (V × V)) (k : ℕ) : Prop :=
  ∃ D : Perm V → Finset V, 24*(∑ f, (D f).card) ≤ k*Fintype.card (Perm V) ∧
    ∀ f, ∀ e ∈ F, e.1 ∉ D f → e.2 ∉ D f → f e.1 < f e.2

variable {F G H : Finset (V × V)} {k l m : ℕ}

theorem Pays.join (a : Pays F k) (b : Pays G l) (cover : H ⊆ F ∪ G) (cost : k+l ≤ m) :
    Pays H m := by
  obtain ⟨D,first,p⟩ := a
  obtain ⟨E,second,q⟩ := b
  refine ⟨fun f => D f ∪ E f,?_,?_⟩
  · have bound := sum_le_sum (s := univ) fun f _ => card_union_le (D f) (E f)
    rw [sum_add_distrib] at bound
    refine (Nat.mul_le_mul_left 24 bound).trans ?_
    rw [mul_add]
    exact (Nat.add_le_add first second).trans (by rw [← add_mul]; exact Nat.mul_le_mul_right _ cost)
  intro f e on left right
  simp only [mem_union,not_or] at left right
  rcases mem_union.mp (cover on) with h|h
  · exact p f e h left.1 right.1
  exact q f e h left.2 right.2

theorem empty : Pays (∅ : Finset (V × V)) k :=
  ⟨fun _ => ∅,by simp,by simp⟩

theorem center (c : V) (on : ∀ e ∈ F, e.1 = c ∨ e.2 = c) : Pays F 24 := by
  refine ⟨fun _ => {c},by simp,?_⟩
  intro f e h l r
  simp only [mem_singleton] at l r
  exact ((on e h).elim l r).elim

theorem event (c : V) (on : ∀ e ∈ F, e.1 = c ∨ e.2 = c)
    (P : Perm V → Prop) [DecidablePred P]
    (good : ∀ f, P f → ∀ e ∈ F, f e.1 < f e.2)
    (rate : 24*Fintype.card (Perm V) ≤ k*Fintype.card (Perm V) +
      24*(∑ f : Perm V, if P f then 1 else 0)) : Pays F k := by
  let D (f) := if P f then (∅ : Finset V) else {c}
  refine ⟨D,?_,?_⟩
  · have eq : (∑ f, (D f).card) + (∑ f, if P f then 1 else 0) = Fintype.card (Perm V) := by
      rw [← sum_add_distrib]
      apply (sum_congr rfl (g := fun _ => 1) ?_).trans (by simp)
      intro f _
      by_cases h : P f <;> simp [D,h]
    omega
  intro f e h l r
  by_cases hit : P f
  · exact good f hit e h
  simp [D,hit] at l r
  exact ((on e h).elim l r).elim

end OnlineReachabilityPreservers.Detour.Glade
