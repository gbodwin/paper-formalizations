import Spanning.PortPacking

namespace Spanning.Lower.Packed
open Finset
variable {n s : ℕ} {V E : Type} (L : Bundle V s ≃ Vertex n) (P : Packed V E s)

def lifted (c : V → Bool) (x : Vertex n) := c (L.symm x).1

theorem key_cut (c : Vertex n → Bool) (x y : Vertex n) :
    c (key x y).1 ≠ c (key x y).2 ↔ c x ≠ c y := by
  rcases le_total x y with h|h
  · simp only [key,min_eq_left h,max_eq_right h]
  · rw [key,min_eq_right h,max_eq_left h];exact ne_comm

theorem wire_cut (c : V → Bool) (e : E) :
    lifted L c (P.wire L e).1 ≠ lifted L c (P.wire L e).2 ↔
      c (P.src e).1 ≠ c (P.dst e) := by
  rw [wire,key_cut]
  simp [lifted]

variable [Fintype V] [Fintype E]

theorem bridge (c : V → Bool) (e : E)
    (only : ∀ f, c (P.src f).1 ≠ c (P.dst f) ↔ f = e) :
    cross (P.graph L) (lifted L c) = {P.wire L e} := by
  ext u
  rw [cross,mem_filter,mem_singleton]
  constructor
  · rintro ⟨m,k⟩
    rcases mem_union.mp m with h|h <;> obtain ⟨f,_,rfl⟩ := mem_image.mp h
    · rw [wire_cut,only] at k
      exact congrArg _ k
    · rw [spoke,key_cut] at k
      simp [lifted] at k
  · rintro rfl
    exact ⟨mem_union_left _ (mem_image_of_mem _ (mem_univ e)),
      (P.wire_cut L c e).mpr ((only e).mpr rfl)⟩

omit [Fintype V] [Fintype E] in
theorem reachable_key {G : Graph (Vertex n)} {x y : Vertex n} (e : key x y ∈ G) :
    Reach G x y := by
  rcases le_total x y with h|h
  · rw [key,min_eq_left h,max_eq_right h] at e
    exact .edge e
  · rw [key,min_eq_right h,max_eq_left h] at e
    exact (Reach.edge e).symm

theorem to_socket (v : V) (t : Option (Socket s)) :
    Reach (P.graph L) (L (v,none)) (L (v,t)) := by
  cases t with
  | none => exact .refl _ _
  | some t =>
    exact reachable_key (mem_union_right _ (mem_image_of_mem (spoke L) (mem_univ (v,t))))

theorem transport [DecidableEq V] {x y : V}
    (h : Reach (univ.image fun e => ((P.src e).1,P.dst e)) x y) :
    Reach (P.graph L) (L (x,none)) (L (y,none)) := by
  obtain ⟨_,w⟩ := h
  induction w with
  | nil => exact .refl _ _
  | edge g =>
    obtain ⟨e,_,eq⟩ := mem_image.mp g
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have u : P.wire L e ∈ P.graph L := mem_union_left _ (mem_image_of_mem _ (mem_univ e))
    exact (P.to_socket L _ _).trans ((reachable_key u).trans (P.to_socket L _ _).symm)
  | rev _ ih => exact ih.symm
  | join _ _ l r => exact l.trans r

theorem connected [DecidableEq V]
    (h : ∀ x y : V, Reach (univ.image fun e => ((P.src e).1,P.dst e)) x y)
    (u v : Vertex n) : Reach (P.graph L) u v := by
  obtain ⟨⟨x,a⟩,rfl⟩ := L.surjective u
  obtain ⟨⟨y,b⟩,rfl⟩ := L.surjective v
  exact (P.to_socket L x a).symm.trans ((P.transport L (h x y)).trans (P.to_socket L y b))

end Spanning.Lower.Packed
