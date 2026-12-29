import DynamicSpanners.Records
namespace DynamicSpanners
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

omit [Fintype V] in
theorem pick_restrict {g h : Graph V} {e : V × V} (sub : g ⊆ h) (eg : e ∈ g)
    (a : e ∈ pick h) : e ∈ pick g := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp a
  refine mem_image.mpr ⟨x,?_,rfl⟩
  by_contra no
  have b := first_new (image_mono (f := (toLex : V × V → V ×ₗ V)) sub) 1 (mem_sdiff.mpr ⟨hx,no⟩)
  exact (mem_sdiff.mp b).2 (mem_image.mpr ⟨_,eg,rfl⟩)

omit [Fintype V] in
theorem pick_same {g h : Graph V} (sub : g ⊆ h) (keeps : pick h ⊆ g) :
    pick g = pick h := by
  have s : pick h ⊆ pick g := fun _ e => pick_restrict sub (keeps e) e
  by_cases ne : h.Nonempty
  · exact (eq_of_subset_of_card_le s ((pick_one _).trans (card_pos.mpr (picked ne)))).symm
  · have empty := not_nonempty_iff_eq_empty.mp ne
    have z : g = ∅ := Finset.eq_empty_of_forall_notMem fun _ e => ne ⟨_,sub e⟩
    rw [z,empty]

/-- Each incoming bucket indexed by (tail center,head vertex) exports at most
one representative, together with the head's center. -/
def exportKey (G : Graph V) (S : Finset V) (p : V × V) :=
  (pick (incoming G S p)) ×ˢ centers G S p.2

def exportTable (G : Graph V) (S : Finset V) (keys : Graph V) :=
  keys.biUnion fun p => (exportKey G S p).image (fun r => (p,r))

theorem export_cost (G : Graph V) (S : Finset V) (keys : Graph V) :
    (exportTable G S keys).card ≤ keys.card := by
  conv => rhs; rw [← Nat.mul_one keys.card]
  apply unionBound
  intro p _
  apply card_image_le.trans
  rw [exportKey,card_product]
  exact Nat.mul_le_mul (pick_one _) (centers_size ..)

def dirty (G : Graph V) (S : Finset V) (u v : V) :=
  touched G S u v ∪ S ×ˢ ({u,v} : Finset V)

theorem dirty_size {G : Graph V} {u v : V} {W : ℕ} (S : Finset V)
    (h : Degree (insert (u,v) G) W) : (dirty G S u v).card ≤ 4*W + 2*S.card := by
  apply (card_union_le ..).trans
  refine Nat.add_le_add (touched_size S h) ?_
  rw [card_product,Nat.mul_comm 2]
  exact Nat.mul_le_mul_left _ ((card_insert_le ..).trans (by simp))

theorem export_stable {G : Graph V} {S : Finset V} {u v : V} {p : V × V}
    (i : p.1 ∈ S) (no : p ∉ dirty G S u v) :
    exportKey (insert (u,v) G) S p = exportKey G S p := by
  have off : p ∉ touched G S u v := fun e => no (mem_union.mpr (.inl e))
  have far : p.2 ∉ ({u,v} : Finset V) := fun e =>
    no (mem_union.mpr (.inr (mem_product.mpr ⟨i,e⟩)))
  rw [exportKey,exportKey,incoming_stable off,centers_stable G S far]

def candidates (G : Graph V) (S : Finset V) (pair : V × V) : Graph V :=
  ((exportTable G S (S ×ˢ univ)).filter fun a =>
    a.1.1 = pair.1 ∧ a.2.2 = pair.2 ∧ pair.1 ≠ pair.2).image fun a => a.2.1

theorem exact_pair (G : Graph V) (S : Finset V) (pair : V × V) :
    pick (candidates G S pair) = pick (between G S pair) := by
  apply pick_same
  · intro e h
    obtain ⟨⟨p,f,j⟩,w,rfl⟩ := mem_image.mp h
    obtain ⟨a,eq,eq',ne⟩ := mem_filter.mp w
    obtain ⟨q,_,z⟩ := mem_biUnion.mp a
    obtain ⟨⟨g,k⟩,r,y⟩ := mem_image.mp z
    cases y
    obtain ⟨c,b⟩ := mem_product.mp r
    obtain ⟨m,u,v⟩ := mem_filter.mp (pick_sub _ c)
    refine mem_filter.mpr ⟨m,?_,?_,ne⟩
    · change p.1 = pair.1 at eq
      rw [← eq]; exact u
    · change j = pair.2 at eq'
      change f.2 = p.2 at v
      change pair.2 ∈ centers G S f.2
      rw [v,← eq']; exact b
  · intro e a
    obtain ⟨m,c,b,ne⟩ := mem_filter.mp (pick_sub _ a)
    let p := (pair.1,e.2)
    have sub : incoming G S p ⊆ between G S pair := by
      intro f h
      obtain ⟨z,y,t⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨z,y,by rw [t]; exact b,ne⟩
    have here : e ∈ pick (incoming G S p) := pick_restrict sub (mem_filter.mpr ⟨m,c,rfl⟩) a
    refine mem_image.mpr ⟨(p,e,pair.2),mem_filter.mpr ⟨?_,rfl,rfl,ne⟩,rfl⟩
    exact mem_biUnion.mpr ⟨p,mem_product.mpr ⟨(center_spec c).2,mem_univ _⟩,
      mem_image.mpr ⟨(e,pair.2),mem_product.mpr ⟨here,b⟩,rfl⟩⟩

end DynamicSpanners
