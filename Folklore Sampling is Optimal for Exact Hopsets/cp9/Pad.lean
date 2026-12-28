import Appendix
namespace BH.Sample
open Finset

theorem exact_vertex_count (n p D : ℕ) : Worst n p D ↔
    ∀ (V : Type) [Fintype V], Fintype.card V = n →
      ∀ E : V → V → Prop, ∃ H : Finset (V × V), H.card ≤ p ∧ Shortcut E H D := by
  classical
  refine ⟨fun w V inst h => w V h.le,?_⟩
  intro w V inst card E
  by_cases ne : Nonempty V
  swap
  · exact ⟨∅,by simp,by simp,fun u => False.elim (ne ⟨u⟩)⟩
  let U := V ⊕ Fin (n-Fintype.card V)
  let f : U → V := Sum.elim id (fun _ => Classical.choice ne)
  let F := fun x y => E (f x) (f y)
  have hc : Fintype.card U = n := by
    simp only [U,Fintype.card_sum,Fintype.card_fin]
    exact Nat.add_sub_of_le card
  obtain ⟨K,b,sol⟩ := w U hc F
  let g := fun x : U × U => (f x.1,f x.2)
  let H := K.image g
  refine ⟨H,card_image_le.trans b,?_,?_⟩
  · intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    obtain ⟨m,q⟩ := sol.1 _ ha
    exact ⟨m,mapPath f (fun _ _ e => e) q⟩
  rintro u v ⟨m,q⟩
  have a : Directed F (.inl u) (.inl v) m := mapPath Sum.inl (fun _ _ e => e) q
  obtain ⟨r,hr,b'⟩ := sol.2 _ _ ⟨m,a⟩
  have sub (x y : U) (h : F x y ∨ (x,y) ∈ K) : E (f x) (f y) ∨ (f x,f y) ∈ H :=
    h.imp id fun he => mem_image.mpr ⟨(x,y),he,rfl⟩
  exact ⟨r,hr,mapPath f (F:=fun x y => E x y ∨ (x,y) ∈ H) sub b'⟩
end BH.Sample
#print axioms BH.Sample.exact_vertex_count
