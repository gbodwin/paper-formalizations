import OnlineReachabilityPreservers.ShoalFlow

/-! Every path of a packing pays a distinct slot of a layered cut. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shoal
open Finset
variable {I : Type*} {L R : I → I → Prop} {K A B C : Finset I}

theorem Flow.bound (flow : Flow L R K) (cut : Cut L R A B C) :
    K.card ≤ A.card + B.card + C.card := by
  classical
  obtain ⟨f,g,fi,gi,paths⟩ := flow
  let a := univ.filter fun i : K => f i ∈ A
  let b := univ.filter fun i : K => i.val ∈ B
  let c := univ.filter fun i : K => g i ∈ C
  have a1 : a.card ≤ A.card :=
    card_le_card_of_injOn f (fun _ h => (mem_filter.mp h).2) fi.injOn
  have b1 : b.card ≤ B.card :=
    card_le_card_of_injOn Subtype.val (fun _ h => (mem_filter.mp h).2) Subtype.val_injective.injOn
  have c1 : c.card ≤ C.card :=
    card_le_card_of_injOn g (fun _ h => (mem_filter.mp h).2) gi.injOn
  have eq : a ∪ b ∪ c = univ := by
    apply eq_univ_of_forall
    intro i
    simpa only [a,b,c,mem_union,mem_filter,mem_univ,true_and,or_assoc] using
      cut (paths i).1 (paths i).2
  have e := card_union_le (a ∪ b) c
  rw [eq,card_univ,Fintype.card_coe] at e
  have := card_union_le a b
  omega

theorem exact_cut [Fintype I] [DecidableEq I] (L R : I → I → Prop) :
    ∃ A B C K, Cut L R A B C ∧ Flow L R K ∧ A.card+B.card+C.card = K.card := by
  obtain ⟨A,B,C,K,cut,flow,le⟩ := duality L R
  exact ⟨A,B,C,K,cut,flow,le_antisymm le (flow.bound cut)⟩

end OnlineReachabilityPreservers.Shoal
