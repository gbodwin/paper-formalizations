import OnlineReachabilityPreservers.InclineCore

/-! Longest predecessor chains color the peeled points. One color
suffices for all points retained on a given row. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Incline
open Finset
variable {α : Type*} {r t : α → α → Prop} {h : ℕ} {S : Finset α}

def Independent (r : α → α → Prop) (S : Finset α) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ r x y

def Strict (r : α → α → Prop) : Prop :=
  (∀ x, ¬ r x x) ∧ ∀ ⦃x y z⦄, r x y → r y z → r x z

theorem levels (rel : Strict r) (small : Short r h S) :
    ∃ f : α → ℕ, (∀ x, f x < h) ∧ ∀ x ∈ S, ∀ y, r x y → f x < f y := by
  classical
  let P (x : α) (C : Finset α) := Chain r C ∧ ∀ z ∈ C, r z x
  let family (x) := S.powerset.filter (P x)
  have ne (x) : (family x).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [P,Chain]⟩⟩
  choose C good best using fun x => exists_max_image (family x) card (ne x)
  have inside (x) := mem_powerset.mp (mem_filter.mp (good x)).1
  have pred (x) := (mem_filter.mp (good x)).2
  refine ⟨fun x => (C x).card,fun x => small _ (inside x) (pred x).1,?_⟩
  intro x on y step
  have off : x ∉ C x := fun m => rel.1 x ((pred x).2 x m)
  have sub : insert x (C x) ∈ family y := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset on (inside x)),?_,?_⟩
    · intro u mu v mv apart
      rcases mem_insert.mp mu with rfl|a <;> rcases mem_insert.mp mv with rfl|b
      · exact (apart rfl).elim
      · exact .inr ((pred _).2 _ b)
      · exact .inl ((pred _).2 _ a)
      exact (pred x).1 _ a _ b apart
    intro u m
    rcases mem_insert.mp m with rfl|a
    · exact step
    exact rel.2 ((pred x).2 _ a) step
  have lt := best y _ sub
  rw [card_insert_of_notMem off] at lt
  exact lt

theorem extract (rel : Strict r) (pos : 0 < h) (small : Short r h S) :
    ∃ A ⊆ S, Independent r A ∧ S.card ≤ h*A.card := by
  obtain ⟨f,bound,mono⟩ := levels rel small
  let B := fun j => S.filter fun x => f x = j
  obtain ⟨k,_,best⟩ := exists_max_image (range h) (fun j => (B j).card) (nonempty_range_iff.mpr pos.ne')
  refine ⟨B k,filter_subset _ _,?_,?_⟩
  · intro x a y b step
    have lt := mono x (mem_filter.mp a).1 y step
    exact lt.ne ((mem_filter.mp a).2.trans (mem_filter.mp b).2.symm)
  rw [card_eq_sum_card_fiberwise (s := S) (t := range h) (f := f) (fun x _ => mem_range.mpr (bound x))]
  exact (sum_le_sum best).trans_eq (by simp)

theorem dichotomy (one : Strict r) (two : Strict t) (pos : 0 < h) (S : Finset α) :
    ∃ U ⊆ S, Core r t h U ∧ ∃ A ⊆ S, (Independent r A ∨ Independent t A) ∧
      S.card ≤ U.card + 2*h*A.card := by
  classical
  obtain ⟨U,u,core,X,x,Y,y,sx,sy,cover⟩ := peel r t pos S
  obtain ⟨A,a,first,pa⟩ := extract one pos sx
  obtain ⟨B,b,second,pb⟩ := extract two pos sy
  have le := (card_le_card cover).trans (card_union_le ..)
  have union := card_union_le U X
  refine ⟨U,u,core,?_⟩
  rcases le_total A.card B.card with small|small
  · refine ⟨B,b.trans y,.inr second,?_⟩
    have := Nat.mul_le_mul_left h small
    rw [mul_assoc]
    omega
  refine ⟨A,a.trans x,.inl first,?_⟩
  have := Nat.mul_le_mul_left h small
  rw [mul_assoc]
  omega

end OnlineReachabilityPreservers.Incline
