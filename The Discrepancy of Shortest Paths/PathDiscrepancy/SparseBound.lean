import PathDiscrepancy.ActiveTips

namespace PathDiscrepancy.Packing
open Finset Ordered
variable {V : Type*} [DecidableEq V] {p q : List V} {A : Finset (Sym2 V)}
variable {U : Finset V} {t : ℕ}

theorem tip_right (nd : p.Nodup) (sz : t ≤ (active A p).card) {x : V}
    (start : p.head? = some x) :
    ∃ F : Finset V, F ⊆ tips A ∩ p.toFinset ∧ F.card = t ∧ ∀ y ∈ F,
      ∃ q : List V, q <:+: p ∧ Ends q x y ∧ (active A p).card ≤ (active A q).card + t := by
  have bound : t ≤ (active A p.reverse).card := by simpa [active,reverse_row] using sz
  obtain ⟨F,sub,card,h⟩ := tip_fringe _ _ (by simpa using nd : p.reverse.Nodup) bound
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

theorem sparse_count (nd : p.Nodup) (sz : 2*t ≤ (active A p).card) :
    t^2 ≤ (tickets (tips A) A t p).card := by
  classical
  obtain ⟨F,inc,card,h⟩ := tip_fringe A t nd (by omega)
  let B := fun x => (tips A).filter (fun y => cert A t p x y)
  have many : ∀ x ∈ F, t ≤ (B x).card := by
    intro x hx
    obtain ⟨q,suf,start,left⟩ := h x hx
    obtain ⟨G,small,count,right⟩ := tip_right (A := A) (t := t)
      (nd.sublist suf.sublist) (by omega) start
    apply count.ge.trans
    apply card_le_card
    intro y hy
    obtain ⟨b,hb,ends,le⟩ := right y hy
    exact mem_filter.mpr ⟨(mem_inter.mp (small hy)).1,
      b,hb.trans suf.isInfix,ends,by omega⟩
  let D := fun x => (B x).image (fun y => (x,y))
  have dis : Set.PairwiseDisjoint (F : Set V) D := by
    intro x _ y _ ne
    apply disjoint_left.mpr
    intro e a b
    obtain ⟨u,_,rfl⟩ := mem_image.mp a
    obtain ⟨v,_,eq⟩ := mem_image.mp b
    exact ne (congrArg Prod.fst eq.symm)
  have incl : F.biUnion D ⊆ tickets (tips A) A t p := by
    intro e he
    obtain ⟨x,hx,m⟩ := mem_biUnion.mp he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp m
    obtain ⟨u,c⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp (inc hx)).1,u⟩,c⟩
  apply le_trans _ (card_le_card incl)
  rw [card_biUnion dis,show t^2 = ∑ _ ∈ F, t by simp [card,pow_two]]
  apply sum_le_sum
  intro x hx
  unfold D
  rw [card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e)]
  exact many _ hx

theorem sparse_bound {P : Finset (List V)}
    (nd : ∀ p ∈ P, p.Nodup) (comp : ∀ p ∈ P, ∀ q ∈ P, Compatible p q)
    (far : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 4*t < dist A p q)
    (long : ∀ p ∈ P, 2*t ≤ (active A p).card) :
    P.card * t^2 ≤ (tips A).card^2 := by
  classical
  have dis : Set.PairwiseDisjoint (P : Set (List V)) (tickets (tips A) A t) := by
    intro p hp q hq ne
    apply disjoint_left.mpr
    intro e a b
    exact (far _ hp _ hq ne).not_ge
      (nearby (comp _ hp _ hq) (mem_filter.mp a).2 (mem_filter.mp b).2)
  have inc : P.biUnion (tickets (tips A) A t) ⊆ tips A ×ˢ tips A :=
    biUnion_subset.mpr fun _ _ => filter_subset _ _
  have cap := card_le_card inc
  rw [card_biUnion dis,card_product,← pow_two] at cap
  apply le_trans _ cap
  rw [show P.card*t^2 = ∑ _ ∈ P, t^2 by simp]
  exact sum_le_sum fun p hp => sparse_count (nd p hp) (long p hp)

end PathDiscrepancy.Packing
