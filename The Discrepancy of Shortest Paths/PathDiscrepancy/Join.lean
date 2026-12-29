import PathDiscrepancy.Hops

/-! Cost and incidence bookkeeping for splicing paths at one shared endpoint.
The gluing operation counts that vertex exactly once. -/
namespace PathDiscrepancy.Ordered
open Finset
variable {V R : Type*} {a : V → V → Prop} {s x t : V} {p q : List V}

def glue (p q : List V) := p.dropLast ++ q

theorem glue_eq (b : List V) (u : V) (c : List V) :
    glue (b ++ [u]) (u::c) = b ++ u::c := by simp [glue]

theorem route_glue (hp : route a s x p) (hq : route a x t q) :
    route a s t (glue p q) := by
  obtain ⟨b,rfl⟩ := List.getLast?_eq_some_iff.mp hp.2.1
  obtain ⟨c,rfl⟩ := List.head?_eq_some_iff.mp hq.1
  rw [glue_eq]
  refine ⟨?_,?_,List.isChain_split.mpr ⟨hp.2.2,hq.2.2⟩⟩
  · cases b <;> exact hp.1
  · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    exact hq.2.1

theorem chain_glue {r : V → V → Prop} (hp : route a s x p) (hq : route a x t q)
    (lp : p.IsChain r) (lq : q.IsChain r) : (glue p q).IsChain r := by
  obtain ⟨b,rfl⟩ := List.getLast?_eq_some_iff.mp hp.2.1
  obtain ⟨c,rfl⟩ := List.head?_eq_some_iff.mp hq.1
  rw [glue_eq]
  exact List.isChain_split.mpr ⟨lp,lq⟩

theorem mem_glue (hp : route a s x p) (hq : route a x t q) (v : V) :
    v ∈ glue p q ↔ v ∈ p ∨ v ∈ q := by
  obtain ⟨b,rfl⟩ := List.getLast?_eq_some_iff.mp hp.2.1
  obtain ⟨c,rfl⟩ := List.head?_eq_some_iff.mp hq.1
  rw [glue_eq]
  simp only [List.mem_append,List.mem_cons]
  tauto

theorem route_reverse (sym : ∀ x y, a x y → a y x) (hp : route a s t p) :
    route a t s p.reverse := by
  refine ⟨by rw [List.head?_reverse,hp.2.1],by rw [List.getLast?_reverse,hp.1],?_⟩
  exact List.isChain_reverse.mpr (hp.2.2.imp (fun {x y} h => sym x y h))

variable [CommRing R]

theorem cost_join (w : V → V → R) (b : List V) (v : V) (c : List V) :
    cost w (b ++ v::c) = cost w (b ++ [v]) + cost w (v::c) := by
  induction b with
  | nil => simp [cost]
  | cons x b ih =>
    cases b with
    | nil => simp [cost]
    | cons y b =>
      change w x y + cost w ((y::b) ++ v::c) =
        (w x y + cost w ((y::b) ++ [v])) + cost w (v::c)
      rw [ih,add_assoc]

theorem cost_glue (w : V → V → R) (hp : route a s x p) (hq : route a x t q) :
    cost w (glue p q) = cost w p + cost w q := by
  obtain ⟨b,rfl⟩ := List.getLast?_eq_some_iff.mp hp.2.1
  obtain ⟨c,rfl⟩ := List.head?_eq_some_iff.mp hq.1
  rw [glue_eq,cost_join]

theorem cost_reverse (w : V → V → R) (sym : ∀ x y, w x y = w y x) (p : List V) :
    cost w p.reverse = cost w p := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    cases p with
    | nil => rfl
    | cons y p =>
      rw [List.reverse_cons,List.reverse_cons,List.append_assoc,List.singleton_append,cost_join]
      rw [List.reverse_cons] at ih
      rw [ih]
      change _ + (w y x + 0) = w x y + _
      rw [sym y x,add_zero,add_comm]

end PathDiscrepancy.Ordered
