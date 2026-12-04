import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic

/-! Coordinate counts in finite families closed under independent replacement. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Classical

/-- In a finite family closed under replacing a coordinate, the share
satisfying a predicate at that coordinate is its uniform share. -/
theorem card_coordinate_filter_mul {I : Type*} [DecidableEq I] {A : I → Type*}
    [∀ i, Fintype (A i)] (family : Finset (∀ i, A i)) (i : I)
    (closed : ∀ f ∈ family, ∀ v : A i, Function.update f i v ∈ family)
    (good : Finset (A i)) :
    (family.filter (fun f => f i ∈ good)).card * Fintype.card (A i) =
      family.card * good.card := by
  by_cases nonempty : family.Nonempty
  · obtain ⟨sample,_⟩ := nonempty
    let rep := sample i
    let bucket (v : A i) := family.filter (fun f => f i = v)
    let weight := (bucket rep).card
    have constant (v : A i) : (bucket v).card = weight := by
      apply card_bij (fun f _ => Function.update f i rep)
      · intro f on
        exact mem_filter.mpr ⟨closed f (mem_filter.mp on).1 rep,Function.update_self i rep f⟩
      · intro f hf g hg equal
        funext j
        by_cases same : j = i
        · subst j
          exact ((mem_filter.mp hf).2).trans ((mem_filter.mp hg).2).symm
        · have sameValue := congrFun equal j
          rwa [Function.update_of_ne same,Function.update_of_ne same] at sameValue
      · intro f on
        let g := Function.update f i v
        have inside : g ∈ bucket v := mem_filter.mpr
          ⟨closed f (mem_filter.mp on).1 v,Function.update_self i v f⟩
        refine ⟨g,inside,?_⟩
        funext j
        by_cases same : j = i
        · subst j
          exact (Function.update_self i rep g).trans ((mem_filter.mp on).2).symm
        · rw [Function.update_of_ne same]
          exact Function.update_of_ne same _ _
    have whole : family.card = Fintype.card (A i)*weight := by
      calc
        _ = ∑ v : A i, (bucket v).card := card_eq_sum_card_fiberwise (f := fun (f : ∀ j, A j) => f i)
          (t := univ) (fun _ _ => mem_univ _)
        _ = _ := by simp [constant]
    let within := family.filter (fun f => f i ∈ good)
    have fiber (v : A i) (member : v ∈ good) :
        within.filter (fun f => f i = v) = bucket v := by
      ext f
      simp only [within,bucket,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ member⟩,h.2⟩⟩
    have filtered : within.card = good.card*weight := by
      calc
        _ = ∑ v ∈ good, (within.filter (fun f => f i = v)).card :=
          card_eq_sum_card_fiberwise (f := fun (f : ∀ j, A j) => f i) (fun _ h => (mem_filter.mp h).2)
        _ = ∑ v ∈ good, weight := sum_congr rfl (fun v h => by rw [fiber v h,constant v])
        _ = _ := by simp
    change within.card * Fintype.card (A i) = _
    rw [filtered,whole]
    ring
  · simp [not_nonempty_iff_eq_empty.mp nonempty]

/-- Even when a second coordinate is chosen from the first coordinate,
its active values have the same bound in each fixed first-coordinate
slice, provided the two coordinates are distinct. -/
theorem independent_chosen_coordinate_bound {I : Type*} [Fintype I] [DecidableEq I]
    {A : I → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (source : I) (other : A source → I) (distinct : ∀ v, other v ≠ source)
    (good : ∀ v, Finset (A (other v))) {den num : ℕ}
    (localBound : ∀ v, den*(good v).card ≤ num*Fintype.card (A (other v))) :
    den*((univ : Finset (∀ i, A i)).filter
      (fun f => f (other (f source)) ∈ good (f source))).card ≤ num*Fintype.card (∀ i, A i) := by
  let selected := (univ : Finset (∀ i, A i)).filter
    (fun f => f (other (f source)) ∈ good (f source))
  let slice (v : A source) := (univ : Finset (∀ i, A i)).filter (fun f => f source = v)
  have bounds (v : A source) :
      den*(selected.filter (fun f => f source = v)).card ≤ num*(slice v).card := by
    have closed : ∀ f ∈ slice v, ∀ a : A (other v), Function.update f (other v) a ∈ slice v := by
      intro f on a
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [Function.update_of_ne (distinct v).symm]
      exact (mem_filter.mp on).2
    have selectedFiber : selected.filter (fun f => f source = v) =
        (slice v).filter (fun f => f (other v) ∈ good v) := by
      ext f
      simp only [selected,slice,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨on,eq⟩
        exact ⟨eq,eq ▸ on⟩
      · rintro ⟨eq,on⟩
        exact ⟨eq.symm ▸ on,eq⟩
    have eq := card_coordinate_filter_mul (slice v) (other v) closed (good v)
    have positive : 0 < Fintype.card (A (other v)) := Fintype.card_pos
    rw [selectedFiber]
    apply Nat.le_of_mul_le_mul_right _ positive
    calc
      _ = den * (((slice v).filter (fun f => f (other v) ∈ good v)).card *
          Fintype.card (A (other v))) := by ring
      _ = (den * (good v).card) * (slice v).card := by rw [eq]; ring
      _ ≤ (num * Fintype.card (A (other v))) * (slice v).card :=
        Nat.mul_le_mul_right _ (localBound v)
      _ = _ := by ring
  have chosenSize : selected.card = ∑ v : A source,
      (selected.filter (fun f => f source = v)).card :=
    card_eq_sum_card_fiberwise (f := fun (f : ∀ i, A i) => f source) (t := univ) (fun _ _ => mem_univ _)
  have universeSize : Fintype.card (∀ i, A i) = ∑ v : A source,(slice v).card :=
    (card_univ).symm.trans
      (card_eq_sum_card_fiberwise (f := fun (f : ∀ i, A i) => f source) (t := univ)
        (fun _ _ => mem_univ _))
  change den*selected.card ≤ _
  rw [chosenSize,universeSize]
  simp only [mul_sum]
  exact sum_le_sum (fun v _ => bounds v)

end OnlineReachabilityPreservers
