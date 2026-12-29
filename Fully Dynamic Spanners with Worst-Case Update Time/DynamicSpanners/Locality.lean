import DynamicSpanners.Cluster

namespace DynamicSpanners
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

def touched (G : Graph V) (S : Finset V) (u v : V) :=
  let H := insert (u,v) G
  ({u,v} : Finset V).biUnion fun x =>
    (centers G S x ∪ centers H S x) ×ˢ out H x

theorem centers_size (G : Graph V) (S : Finset V) (x : V) : (centers G S x).card ≤ 1 := by
  rw [centers,first_size]; exact min_le_left ..

theorem touched_size {G : Graph V} (S : Finset V) {u v : V} {W : ℕ}
    (h : Degree (insert (u,v) G) W) : (touched G S u v).card ≤ 4*W := by
  let H := insert (u,v) G
  let f := fun x => (centers G S x ∪ centers H S x) ×ˢ out H x
  have b (x : V) : (f x).card ≤ 2*W := by
    unfold f
    rw [card_product]
    exact Nat.mul_le_mul ((card_union_le ..).trans
      (Nat.add_le_add (centers_size ..) (centers_size ..))) (h x)
  have pair : ({u,v} : Finset V).card ≤ 2 := (card_insert_le ..).trans (by simp)
  exact (unionBound {u,v} f _ fun i _ => b i).trans
    ((Nat.mul_le_mul_right _ pair).trans (by rw [← Nat.mul_assoc]))

theorem centers_stable (G : Graph V) (S : Finset V) {u v x : V}
    (h : x ∉ ({u,v} : Finset V)) : centers (insert (u,v) G) S x = centers G S x := by
  have eq : nbr (insert (u,v) G) x = nbr G x := by
    simp at h
    ext; simp [nbr,h.1,h.2]
  rw [centers,centers,eq]

theorem incoming_stable {G : Graph V} {S : Finset V} {u v : V} {p : V × V}
    (h : p ∉ touched G S u v) : incoming (insert (u,v) G) S p = incoming G S p := by
  ext ⟨x,y⟩
  by_cases hx : x ∈ ({u,v} : Finset V)
  · have bad (e : (x,y) ∈ insert (u,v) G) (a : p.1 ∈ centers G S x ∪ centers (insert (u,v) G) S x)
        (b : y = p.2) : False := by
      subst y
      exact h (mem_biUnion.mpr ⟨x,hx,mem_product.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,e⟩⟩⟩)
    constructor
    · intro a
      obtain ⟨e,c,b⟩ := mem_filter.mp a
      exact False.elim (bad e (mem_union.mpr (.inr c)) b)
    · intro a
      obtain ⟨e,c,b⟩ := mem_filter.mp a
      exact False.elim (bad (mem_insert_of_mem e) (mem_union.mpr (.inl c)) b)
  · have ne : x ≠ u := fun e => hx (e ▸ mem_insert_self ..)
    simp [incoming,ne,centers_stable G S hx]

/-- Explicit patch of a maintained table. Values of touched buckets are specified
extensionally. The theorem bounds the keys which have to be refreshed. -/
def patch (G : Graph V) (S : Finset V) (u v : V) (p : V × V) :=
  if p ∈ touched G S u v then incoming (insert (u,v) G) S p else incoming G S p

theorem patch_correct (G : Graph V) (S : Finset V) (u v : V) :
    patch G S u v = incoming (insert (u,v) G) S := by
  funext p
  unfold patch
  split
  · rfl
  next h => exact (incoming_stable h).symm

end DynamicSpanners
