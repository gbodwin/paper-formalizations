import Spanning.Perms

namespace Spanning.Shuffle
open Finset
variable {A B : Type} [DecidableEq B] {E : Finset A} {F : Finset B} {f : A → B}

structure EvenMap (E : Finset A) (F : Finset B) (f : A → B) (m : ℕ) : Prop where
  pos : 0 < m
  safe : ∀ x ∈ E, f x ∈ F
  fibers : ∀ y ∈ F, (E.filter fun x => f x = y).card = m

namespace EvenMap
variable {m : ℕ}

theorem count (h : EvenMap E F f m) : E.card = F.card*m := by
  rw [card_eq_sum_card_fiberwise (s := E) (t := F) (f := f) (fun _ => h.safe _)]
  exact (sum_congr rfl h.fibers).trans (by simp)

theorem restricted (h : EvenMap E F f m) (p : B → Prop) [DecidablePred p] :
    EvenMap (E.filter fun x => p (f x)) (F.filter p) f m := by
  refine ⟨h.pos,fun x hx => ?_,fun y hy => ?_⟩
  · obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h.safe x a,b⟩
  · obtain ⟨a,b⟩ := mem_filter.mp hy
    rw [filter_filter,← h.fibers y a]
    apply congrArg Finset.card
    apply filter_congr
    exact fun x _ => ⟨And.right,fun e => ⟨e.symm ▸ b,e⟩⟩

theorem transfer (h : EvenMap E F f m) {p : B → Prop} [DecidablePred p] {q : ℕ}
    (tail : q*(F.filter p).card ≤ F.card) :
    q*(E.filter fun x => p (f x)).card ≤ E.card := by
  rw [(h.restricted p).count,h.count,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ tail

variable {J : Type} [Fintype J] [DecidableEq J]

theorem parallel {D : J → Finset A} {T : J → Finset B} {g : J → A → B} {c : J → ℕ}
    (a : ∀ j, EvenMap (D j) (T j) (g j) (c j)) :
    EvenMap (Fintype.piFinset D) (Fintype.piFinset T) (fun x j => g j (x j)) (∏ j, c j) := by
  have pos (s : Finset J) : 0 < ∏ j ∈ s, c j := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s h ih =>
      rw [prod_insert h]
      exact Nat.mul_pos (a i).pos ih
  refine ⟨pos univ,fun x hx => ?_,fun y hy => ?_⟩
  · exact Fintype.mem_piFinset.mpr fun j => (a j).safe _ (Fintype.mem_piFinset.mp hx j)
  · let U := fun j => (D j).filter fun x => g j x = y j
    have e : ((Fintype.piFinset D).filter fun x => (fun j => g j (x j)) = y) =
        Fintype.piFinset U := by
      ext x
      simp only [mem_filter,Fintype.mem_piFinset,funext_iff,U,forall_and]
    rw [e,Fintype.card_piFinset]
    exact prod_congr rfl fun j _ => (a j).fibers _ (Fintype.mem_piFinset.mp hy j)

end EvenMap
end Spanning.Shuffle
