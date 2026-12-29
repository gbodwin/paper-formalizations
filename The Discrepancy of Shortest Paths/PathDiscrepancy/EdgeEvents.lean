import PathDiscrepancy.Pieces

/-! The three printed events on one sample space. Also give the edge
covering assertion of Proposition 5.7 with unordered edge columns. -/
namespace PathDiscrepancy.Edges
open Finset
universe u
variable {V : Type u} [DecidableEq V]
variable {P C : Finset (List V)} {Y : Finset V} {k : ℕ}

def outsideBoth (C : Finset (List V)) (Y : Finset V) :=
  ((Y \ occupied C) ×ˢ (Y \ occupied C)).image key

theorem outside_ends {x y : V} :
    key (x,y) ∈ outsideBoth C Y ↔ x ∈ Y \ occupied C ∧ y ∈ Y \ occupied C := by
  constructor
  · intro he
    obtain ⟨⟨u,v⟩,h,e⟩ := mem_image.mp he
    obtain ⟨hu,hv⟩ := mem_product.mp h
    change s(u,v) = s(x,y) at e
    rcases (Sym2.mk_eq_mk_iff (p := (u,v)) (q := (x,y))).mp e with a|a
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
      exact ⟨hu,hv⟩
    · change (u,v) = (y,x) at a
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
      exact ⟨hv,hu⟩
  exact fun h => mem_image.mpr ⟨(x,y),mem_product.mpr h,rfl⟩

theorem cover_edges (h : Cover P Y k C) (hc : Contiguous P)
    {q : List V} (hq : q ∈ P) : (row q ∩ outsideBoth C Y).card < k := by
  let Z := Y \ occupied C
  have le : row q ∩ outsideBoth C Y ⊆ (leftover q Z ∅).image key := by
    intro e he
    obtain ⟨m,t⟩ := mem_inter.mp he
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
    obtain ⟨hx,hy⟩ := outside_ends.mp t
    exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨List.mem_toFinset.mpr hp,hx,hy,by simp⟩,rfl⟩
  apply lt_of_le_of_lt ((card_le_card le).trans (card_image_le.trans (final_remainder q Z)))
  have nd : (retain Z q).Nodup := (hc.simple q hq).filter _
  rw [← List.toFinset_card_of_nodup nd,
    retain_toFinset]
  have eq : Z ∩ q.toFinset = (Y ∩ q.toFinset) \ occupied C := by
    ext x
    simp only [Z,mem_inter,mem_sdiff]
    tauto
  rw [eq]
  exact h.remainder _ hq

theorem separate_events (tail : UniformTail.{u}) (h : Cover P Y k C) (hc : Undirected P)
    (sub : ∀ q ∈ P, q.toFinset ⊆ Y) (cap : C.card ≤ k)
    (budget : ∀ q ∈ P, (leftover q Y C).card ≤ k + 2*C.card)
    (r : ℕ) (R : Finset (Sym2 V)) (real : R ⊆ ground P) :
    let good := fun Z : Finset (Sym2 V) => 2^r * (failures (C.disjSum R) P
        (fun b q => linearAnswer Z (row q) (edgeColor C R b)) (8*k*r)).card ≤
      2 * P.card * 2^(C.disjSum R).card
    good (R ∩ ground C) ∧ good (R ∩ outsideBoth C Y) ∧
    good (R \ (ground C ∪ outsideBoth C Y)) := by
  refine ⟨piece tail h hc sub cap budget r real inter_subset_left ?_,
    piece tail h hc sub cap budget r real inter_subset_left ?_,
    piece tail h hc sub cap budget r real sdiff_subset ?_⟩
  · intro b hb
    exact .inl fun x hx hr => mem_inter.mpr ⟨hr,mem_biUnion.mpr ⟨b,hb,hx⟩⟩
  · intro b hb
    right
    intro x hx hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp (mem_inter.mp hz).2
    have first := (uses_ends ((mem_row b e).mp hx)).1
    exact (mem_sdiff.mp (mem_product.mp he).1).2
      (mem_biUnion.mpr ⟨b,hb,List.mem_toFinset.mpr first⟩)
  intro b hb
  exact .inr fun x hx hz => (mem_sdiff.mp hz).2
    (mem_union.mpr (.inl (mem_biUnion.mpr ⟨b,hb,hx⟩)))

end PathDiscrepancy.Edges
