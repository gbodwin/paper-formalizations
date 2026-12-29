import PolynomialVFT.Sweep
namespace PolynomialVFT
open Finset Relation
namespace Propagation
variable {V : Type} [DecidableEq V]


variable {U : Finset (Node V)} {A : Finset (Arc V)} {a : Arc V} {z : State V} {m : ℕ}

theorem step (h : Valid z U A m) (ha : a ∈ U ×ˢ U) :
    Valid (push z a) U (insert a A) (m+1) ∧ z.paid ≤ (push z a).paid := by
  refine ⟨⟨h.enumeration,h.simple,h.graph.next ha,congrArg Nat.succ h.tick,
    fun s hs => (local_step h ha s hs).1,?_,?_⟩,by simp only [push]; omega⟩
  · intro s hs
    have hh := (local_step h ha s hs).2
    have := h.fuel s hs
    omega
  · let f := fun x => refresh z.adj a z.clock (z.rows x)
    have hs : (sweep z.rows f z.domain).2 + bank U (push z a) ≤ bank U z + 14*U.card := by
      rw [sweep_sum _ _ _ h.simple,h.enumeration,bank,bank,← sum_add_distrib]
      have hc : 14*U.card = ∑ _x ∈ U, (14 : ℕ) := by simp [mul_comm]
      rw [hc,← sum_add_distrib]
      apply sum_le_sum
      intro x hx
      have ht := (local_step h ha x hx).2
      unfold f
      omega
    have hu : 0 < U.card := card_pos.mpr ⟨a.1,(mem_product.mp ha).1⟩
    have hb := h.bound
    change z.paid + (sweep z.rows f z.domain).2 + 4 + _ ≤ _
    rw [mul_add,mul_one]
    omega

/-- Closed incremental reachability construction. Choice of enumeration is
the only non-executable part of the initialization adapter. -/
noncomputable def incremental (V : Type) [DecidableEq V] : Incremental V where
  State := State V
  C := 18
  pos := by decide
  init U := start U.toList
  push := push
  ask z := z.rows
  cost z := z.paid
  good := Valid
  empty U := by simpa using initial U.toList U.nodup_toList
  step _ _ _ _ _ h ha := step h ha
  read _ _ _ _ _ _ h hx _ := h.exactRows _ hx _
  bound _ U _ m h := by
    have := h.bound
    rw [mul_add,← mul_assoc]
    omega

theorem history (L : List (Node V)) (hl : L.Nodup) (E : List (Arc V))
    (he : ∀ a ∈ E, a ∈ L.toFinset ×ˢ L.toFinset) :
    Valid (E.foldl push (start L)) L.toFinset E.toFinset E.length := by
  have aux (l : List (Arc V)) (hl' : ∀ a ∈ l, a ∈ L.toFinset ×ˢ L.toFinset)
      (z : State V) (A : Finset (Arc V)) (m : ℕ) (h : Valid z L.toFinset A m) :
      Valid (l.foldl push z) L.toFinset (A ∪ l.toFinset) (m+l.length) := by
    induction l generalizing z A m with
    | nil => simpa
    | cons a l ih =>
      have hn := (step h (hl' a (by simp))).1
      rw [List.foldl_cons,List.toFinset_cons,union_insert,← insert_union,List.length_cons,
        show m+(l.length+1) = m+1+l.length by omega]
      exact ih (fun b hb => hl' b (.tail a hb)) _ _ _ hn
  simpa using aux E he _ _ _ (initial L hl)

/-- Finite form of Theorem 4.1 with no supplied reachability or cost premise.
Every insertion sequence is allowed, including loops and repetitions. -/
theorem theorem41 (L : List (Node V)) (hl : L.Nodup) (E : List (Arc V))
    (he : ∀ a ∈ E, a ∈ L.toFinset ×ˢ L.toFinset) :
    let z := E.foldl push (start L)
    z.paid ≤ 4*L.length^2 + 18*L.length*E.length ∧
    ∀ s ∈ L, ∀ y, z.rows s y = true ↔ connected E.toFinset s y := by
  have h := history L hl E he
  refine ⟨?_,fun s hs => h.exactRows s (List.mem_toFinset.mpr hs)⟩
  have ht := h.bound
  rw [List.toFinset_card_of_nodup hl] at ht
  exact (Nat.le_add_right _ _).trans ht
end Propagation
end PolynomialVFT
