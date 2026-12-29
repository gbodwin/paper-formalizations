import PathDiscrepancy.Fringe

namespace PathDiscrepancy.Packing
open Finset Ordered
variable {V : Type*} [DecidableEq V] {p q : List V} {A : Finset (Sym2 V)}
variable {U : Finset V} {t : ℕ}

def cert (A : Finset (Sym2 V)) (t : ℕ) (p : List V) (x y : V) :=
  ∃ q, q <:+: p ∧ Ends q x y ∧ (active A p).card ≤ (active A q).card + 2*t

noncomputable def tickets (U : Finset V) (A : Finset (Sym2 V)) (t : ℕ) (p : List V) := by
  classical
  exact (U ×ˢ U).filter (fun e => cert A t p e.1 e.2)

theorem fringe_right (nd : p.Nodup) (sz : t ≤ (active A p).card) {x : V}
    (start : p.head? = some x) :
    ∃ F : Finset V, F ⊆ p.toFinset ∧ F.card = t ∧ ∀ y ∈ F,
      ∃ q : List V, q <:+: p ∧ Ends q x y ∧ (active A p).card ≤ (active A q).card + t := by
  have bound : t ≤ (active A p.reverse).card := by simpa [active,reverse_row] using sz
  obtain ⟨F,sub,card,h⟩ := fringe _ _ (by simpa using nd : p.reverse.Nodup) bound
  refine ⟨F,by simpa using sub,card,?_⟩
  intro y hy
  obtain ⟨q,suf,head,le⟩ := h _ hy
  have ne : q ≠ [] := by rintro rfl; simp at head
  have last : q.getLast? = some x := by
    have eq : p.reverse.getLast? = some x := by rw [List.getLast?_reverse,start]
    obtain ⟨r,e⟩ := suf
    rwa [← e,List.getLast?_append_of_ne_nil _ ne] at eq
  refine ⟨q.reverse,by simpa using suf.isInfix.reverse,
    ⟨by rw [List.head?_reverse,last],by rw [List.getLast?_reverse,head]⟩,?_⟩
  simpa [active,reverse_row] using le

theorem ticket_count (nd : p.Nodup) (sub : p.toFinset ⊆ U) (sz : 2*t ≤ (active A p).card) :
    t^2 ≤ (tickets U A t p).card := by
  classical
  obtain ⟨F,inc,card,h⟩ := fringe A t nd (by omega)
  let B := fun x => U.filter (fun y => cert A t p x y)
  have many : ∀ x ∈ F, t ≤ (B x).card := by
    intro x hx
    obtain ⟨q,suf,start,left⟩ := h x hx
    obtain ⟨G,small,count,right⟩ := fringe_right (A := A) (t := t)
      (nd.sublist suf.sublist) (by omega) start
    apply count.ge.trans
    apply card_le_card
    intro y hy
    obtain ⟨b,hb,ends,le⟩ := right y hy
    exact mem_filter.mpr ⟨sub (List.mem_toFinset.mpr (suf.subset (List.mem_toFinset.mp (small hy)))),
      b,hb.trans suf.isInfix,ends,by omega⟩
  let D := fun x => (B x).image (fun y => (x,y))
  have dis : Set.PairwiseDisjoint (F : Set V) D := by
    intro x _ y _ ne
    apply disjoint_left.mpr
    intro e a b
    obtain ⟨u,_,rfl⟩ := mem_image.mp a
    obtain ⟨v,_,eq⟩ := mem_image.mp b
    exact ne (congrArg Prod.fst eq.symm)
  have incl : F.biUnion D ⊆ tickets U A t p := by
    intro e he
    obtain ⟨x,hx,m⟩ := mem_biUnion.mp he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp m
    obtain ⟨u,c⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_product.mpr ⟨sub (inc hx),u⟩,c⟩
  apply le_trans _ (card_le_card incl)
  rw [card_biUnion dis,show t^2 = ∑ _ ∈ F, t by simp [card,pow_two]]
  apply sum_le_sum
  intro x hx
  unfold D
  rw [card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e)]
  exact many _ hx

end PathDiscrepancy.Packing
