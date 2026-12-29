import OptimalInner.Attachment
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Int.Interval

namespace OptimalInner.Attach
open Core Site

variable {m ν f d : ℕ} {p q : Pt} {t : Tag m ν} {a b : Site m ν}

def points (m f : ℕ) := Finset.univ.image (embed (m := m) (f := f))
def tags (m ν : ℕ) : Finset (Tag m ν) := Finset.univ
def treeCost (m ν d : ℕ) := 8*m^3*ν*(128*d*ν^2*m)
def interiors (m ν d : ℕ) :=
  (Tree.nodes d (scale m ν)).erase (Tree.leaf 0)
def vertices (m ν f d : ℕ) : Finset (Site m ν) :=
  ((points m f).image grid) ∪ ((tags m ν ×ˢ interiors m ν d).image (fun z => lift f z.1 z.2))

theorem points_iff : p ∈ points m f ↔ Grid m f p := by
  constructor
  · intro hp
    obtain ⟨v,-,rfl⟩ := Finset.mem_image.mp hp
    exact inside_box v
  · intro hp
    obtain ⟨v,hv⟩ := (boxEquiv m f).surjective ⟨p,hp⟩
    exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,congrArg Subtype.val hv⟩

theorem points_card (m f : ℕ) : (points m f).card = 160000*m^3*f^2 := by
  have inj : Function.Injective (embed (m := m) (f := f)) :=
    fun _ _ e => (boxEquiv m f).injective (Subtype.ext e)
  rw [points,Finset.card_image_of_injective _ inj,Finset.card_univ]
  exact (finite_sizes m 0 f).1

theorem tags_card (m ν : ℕ) : (tags m ν).card = 8*m^3*ν := by
  rw [tags,Finset.card_univ,Fintype.card_prod,Fintype.card_bool,(finite_sizes m ν 0).2.2.1]
  ring

theorem leaf_zero (h : Size m ν f d) : Tree.leaf 0 ∈ Tree.nodes d (scale m ν) :=
  Tree.leaf_mem (scale_pos h) (pow_pos (by decide) _)

theorem grid_mem (hp : Grid m f p) : grid p ∈ vertices m ν f d :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p,points_iff.mpr hp,rfl⟩)

theorem attached_mem (h : Size m ν f d) (t : Tag m ν) {v : Tree.Node}
    (hv : v ∈ Tree.nodes d (scale m ν)) : lift f t v ∈ vertices m ν f d := by
  by_cases e : v = Tree.leaf 0
  · let i : Fin ν := ⟨0,nu_pos h⟩
    rw [show v = Tree.leaf i.val from e,lift_leaf]
    exact grid_mem (endpoint_in h t i)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(t,v),
      Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_erase.mpr ⟨e,hv⟩⟩,rfl⟩)

theorem root_mem (h : Size m ν f d) (t : Tag m ν) :
    branch t (Tree.root d) ∈ vertices m ν f d := by
  rw [← lift_root h]
  exact attached_mem h t (Finset.mem_insert_self ..)

theorem endpoints (h : Size m ν f d) (e : Edge f d a b) :
    a ∈ vertices m ν f d ∧ b ∈ vertices m ν f d := by
  rcases e with ⟨p,q,rfl,rfl,hp,hq,-⟩ | ⟨t,u,v,rfl,rfl,⟨hu,rfl⟩ | ⟨hv,rfl⟩⟩
  · exact ⟨grid_mem hp,grid_mem hq⟩
  · exact ⟨attached_mem h t (Finset.mem_insert_of_mem hu),
      attached_mem h t (Tree.up_mem (scale_pos h) hu)⟩
  · exact ⟨attached_mem h t (Tree.up_mem (scale_pos h) hv),
      attached_mem h t (Finset.mem_insert_of_mem hv)⟩

theorem tree_count (h : Size m ν f d) :
    (tags m ν ×ˢ Tree.children d (scale m ν)).card = treeCost m ν d := by
  rw [Finset.card_product,tags_card,Tree.child_count,← h.power,treeCost,scale]
  ring

theorem claim_A_7 (h : Size m ν f d) :
    160000*m^3*f^2 ≤ (vertices m ν f d).card ∧
    (vertices m ν f d).card ≤ 160000*m^3*f^2 + treeCost m ν d := by
  have eq : ((points m f).image (grid (m := m) (ν := ν))).card = 160000*m^3*f^2 := by
    rw [Finset.card_image_of_injective _ (fun _ _ => Site.grid.inj),points_card]
  have eq' : (tags m ν ×ˢ interiors m ν d).card = treeCost m ν d := by
    rw [← tree_count h,Finset.card_product,Finset.card_product,interiors,
      Finset.card_erase_of_mem (leaf_zero h),Tree.node_count,Tree.child_count]
    simp
  rw [vertices,← eq,← eq']
  exact ⟨Finset.card_le_card Finset.subset_union_left,
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)⟩

end OptimalInner.Attach

namespace OptimalInner.Attach
open Core Site
open scoped Classical
variable {m ν f d : ℕ} {p q : Pt} {t : Tag m ν} {a b : Site m ν}

theorem lift_inj (f : ℕ) (t : Tag m ν) : Function.Injective (lift f t) := by
  intro u v e
  by_cases g : ∃ p, lift f t u = grid p
  · obtain ⟨p,hp⟩ := g
    obtain ⟨i,hi,ei⟩ := lift_grid hp
    obtain ⟨j,hj,ej⟩ := lift_grid (e.symm.trans hp)
    have eq := endpoint_inj t (ei.symm.trans ej)
    rw [hi,hj,eq]
  · have h : lift f t u = branch t u := by
      unfold lift at *
      split
      · next h => exact (g ⟨_,dite_eq_left h⟩).elim
      · rfl
    exact (lift_branch (e.symm.trans h)).symm

theorem no_loop (h : Size m ν f d) (a : Site m ν) : ¬ Edge f d a a := by
  rintro (⟨p,q,rfl,e,-,-,step⟩ | ⟨s,u,v,rfl,e,step⟩)
  · have := Site.grid.inj e
    subst q
    rcases step with unit | ⟨w,hw,eq | eq⟩
    · rcases unit with u | u | u | u <;> obtain ⟨x,y⟩ := p <;> simp at u <;> omega
    all_goals
      have ht := congrArg Prod.fst eq
      simp only [jump] at ht
      have := h.mpos
      unfold Dir at hw
      omega
  · have := lift_inj f s e
    subst v
    rcases step with ⟨-,eq⟩ | ⟨-,eq⟩ <;>
      have hh := Tree.height_up u (scale m ν) <;> rw [eq] at hh <;> omega

noncomputable def pairs (m ν f d : ℕ) :=
  ((vertices m ν f d ×ˢ vertices m ν f d).filter
    (fun e => Edge f d e.1 e.2)).image (fun e => ({e.1,e.2} : Finset (Site m ν)))

theorem pair_iff (h : Size m ν f d) : ({a,b} : Finset (Site m ν)) ∈ pairs m ν f d ↔ Edge f d a b := by
  constructor
  · intro mem
    obtain ⟨⟨x,y⟩,he,eq⟩ := Finset.mem_image.mp mem
    have hxy : Edge f d x y := (Finset.mem_filter.mp he).2
    have eq' := congrArg (fun s : Finset (Site m ν) => (s : Set (Site m ν))) eq
    simp only [Finset.coe_insert,Finset.coe_singleton] at eq'
    rcases Set.pair_eq_pair_iff.mp eq' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hxy
    · exact edge_reverse f d _ _ hxy
  · intro e
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr (endpoints h e),e⟩,rfl⟩

def gridEdges (m ν f : ℕ) :=
  let pts := points m f
  let single := fun (p q : Pt) => ({grid p,grid q} : Finset (Site m ν))
  (pts.image (fun p => single p (p.1+1,p.2))) ∪
  (pts.image (fun p => single p (p.1,p.2+1))) ∪
  ((pts ×ˢ Finset.Ico (12*(m : ℤ)) (16*m)).image (fun z => single z.1 (jump z.1 z.2)))

def treeEdges (m ν f d : ℕ) :=
  (tags m ν ×ˢ Tree.children d (scale m ν)).image
    (fun z => ({lift f z.1 z.2,lift f z.1 (Tree.up (scale m ν) z.2)} : Finset (Site m ν)))

theorem grid_cover (e : UnitStep m f p q) :
    ({grid p,grid q} : Finset (Site m ν)) ∈ gridEdges m ν f := by
  obtain ⟨hp,hq,step⟩ := e
  have h₁ := points_iff.mpr hp
  have h₂ := points_iff.mpr hq
  unfold gridEdges
  simp only [Finset.mem_union]
  rcases step with (rfl|rfl|rfl|rfl) | ⟨w,hw,rfl|rfl⟩
  · exact Or.inl (Or.inl (Finset.mem_image.mpr ⟨_,h₁,rfl⟩))
  · left; left
    exact Finset.mem_image.mpr ⟨_,h₂,by simp [Finset.pair_comm]⟩
  · exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨_,h₁,rfl⟩))
  · left; right
    exact Finset.mem_image.mpr ⟨_,h₂,by simp [Finset.pair_comm]⟩
  · exact Or.inr (Finset.mem_image.mpr
      ⟨(p,w),Finset.mem_product.mpr ⟨h₁,Finset.mem_Ico.mpr hw⟩,rfl⟩)
  · exact Or.inr (Finset.mem_image.mpr
      ⟨(q,w),Finset.mem_product.mpr ⟨h₂,Finset.mem_Ico.mpr hw⟩,Finset.pair_comm ..⟩)

theorem edge_cover (m ν f d : ℕ) :
    pairs m ν f d ⊆ gridEdges m ν f ∪ treeEdges m ν f d := by
  intro e he
  obtain ⟨⟨a,b⟩,mem,rfl⟩ := Finset.mem_image.mp he
  have step : Edge f d a b := (Finset.mem_filter.mp mem).2
  rcases step with ⟨p,q,rfl,rfl,h⟩ | ⟨t,u,v,rfl,rfl,⟨hu,rfl⟩ | ⟨hv,rfl⟩⟩
  · exact Finset.mem_union_left _ (grid_cover h)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(t,u),
      Finset.mem_product.mpr ⟨Finset.mem_univ _,hu⟩,rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(t,v),
      Finset.mem_product.mpr ⟨Finset.mem_univ _,hv⟩,Finset.pair_comm ..⟩)

theorem edge_upper (h : Size m ν f d) :
    (pairs m ν f d).card ≤ 160000*m^3*f^2*(4*m+2) + treeCost m ν d := by
  apply (Finset.card_le_card (edge_cover m ν f d)).trans
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add
  · unfold gridEdges
    have h₁ : (Finset.Ico (12*(m : ℤ)) (16*m)).card = 4*m := by
      rw [Int.card_Ico]
      omega
    apply (Finset.card_union_le _ _).trans
    apply (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)) Finset.card_image_le).trans
    rw [Finset.card_product,h₁,points_card]
    exact le_of_eq (by ring)
  · exact Finset.card_image_le.trans_eq (tree_count h)

end OptimalInner.Attach

namespace OptimalInner.Attach
open Core Site Band

variable {m ν f d : ℕ}

def asGrid (m ν : ℕ) (s : Finset Pt) := s.image (grid (m := m) (ν := ν))

theorem asGrid_inj (m ν : ℕ) : Function.Injective (asGrid m ν) := by
  intro s t h
  ext p
  have mem (u : Finset Pt) : grid p ∈ asGrid m ν u ↔ p ∈ u := by simp [asGrid]
  rw [← mem,← mem,h]

theorem core_present (h : Size m ν f d) (e : EdgeId m ν f) :
    asGrid m ν (edge e) ∈ pairs m ν f d := by
  obtain ⟨⟨a,i,j⟩,k⟩ := e
  obtain ⟨-,-,w,g⟩ := matched_route a i j h.size
  simp only [asGrid,edge,vertex,Finset.image_insert,Finset.image_singleton]
  exact (pair_iff h).mpr (grid_step _ _ ⟨g _ k.isLt.le,g _ k.isLt,w _ k.isLt⟩)

theorem edge_lower (h : Size m ν f d) :
    4*m^3*ν^2*f ≤ (pairs m ν f d).card := by
  let A := Finset.univ.image (edge (m := m) (ν := ν) (f := f))
  have sub : A.image (asGrid m ν) ⊆ pairs m ν f d := by
    intro e he
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨k,-,rfl⟩ := Finset.mem_image.mp hs
    exact core_present h k
  have card := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (asGrid_inj m ν)] at card
  rw [← private_count]
  exact card

theorem tree_not_grid {t : Tag m ν} {u v : Tree.Node} {p q : Pt}
    (e : Tree.Adj d (scale m ν) u v) (hu : lift f t u = grid p) (hv : lift f t v = grid q) :
    False := by
  obtain ⟨i,hi,-⟩ := lift_grid hu
  obtain ⟨j,hj,-⟩ := lift_grid hv
  have h₁ : Tree.height (scale m ν) u = 0 := by simp [hi,Tree.leaf,Tree.height,Tree.span]
  have h₂ : Tree.height (scale m ν) v = 0 := by simp [hj,Tree.leaf,Tree.height,Tree.span]
  rcases e with ⟨-,eq⟩ | ⟨-,eq⟩
  · rw [← eq,Tree.height_up] at h₂
    omega
  · rw [← eq,Tree.height_up] at h₁
    omega

end OptimalInner.Attach

namespace OptimalInner.Attach
open Core Site

variable {m ν f d : ℕ}

def port (d : ℕ) (side : Bool) (p : Idx m × Fin ν) :=
  branch (m := m) (ν := ν) (side,p) (Tree.root d)
def ports (m ν d : ℕ) (side : Bool) :=
  Finset.univ.image (port (m := m) (ν := ν) d side)
def block (ν d : ℕ) (side : Bool) (a : Idx m) :=
  Finset.univ.image (fun i : Fin ν => port d side (a,i))
def critical (m ν d : ℕ) :=
  Finset.univ.image (fun e : PairId m ν =>
    (port d false (e.1,e.2.1),port d true (e.1,e.2.2)))

theorem port_inj (d : ℕ) (side : Bool) :
    Function.Injective (port (m := m) (ν := ν) d side) := by
  intro x y h
  exact (Prod.mk.inj (Site.branch.inj h).1).2

theorem port_counts (m ν d : ℕ) (side : Bool) :
    (ports m ν d side).card = 4*m^3*ν ∧
    (critical m ν d).card = 4*m^3*ν^2 := by
  constructor
  · rw [ports,Finset.card_image_of_injective _ (port_inj d side),Finset.card_univ]
    exact (finite_sizes m ν 0).2.2.1
  · unfold critical
    rw [Finset.card_image_of_injective,Finset.card_univ]
    · exact (finite_sizes m ν 0).2.2.2.1
    · rintro ⟨a,i,j⟩ ⟨b,k,l⟩ e
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
      have p := Prod.mk.inj (port_inj d false e₁)
      have q := Prod.mk.inj (port_inj d true e₂)
      exact Prod.ext p.1 (Prod.ext p.2 q.2)

theorem block_size (ν d : ℕ) (side : Bool) (a : Idx m) :
    (block ν d side a).card = ν := by
  unfold block
  rw [Finset.card_image_of_injective,Finset.card_univ,Fintype.card_fin]
  intro i j e
  exact (Prod.mk.inj (port_inj d side e)).2

theorem partition (side : Bool) (x : Site m ν) :
    x ∈ ports m ν d side ↔ ∃! a, x ∈ block ν d side a := by
  constructor
  · intro h
    obtain ⟨⟨a,i⟩,-,rfl⟩ := Finset.mem_image.mp h
    refine ⟨a,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,?_⟩
    intro b hb
    obtain ⟨j,-,he⟩ := Finset.mem_image.mp hb
    exact (Prod.mk.inj (port_inj d side he)).1
  · rintro ⟨a,h,-⟩
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨(a,i),Finset.mem_univ _,rfl⟩

theorem complete_blocks (u v : Site m ν) :
    (u,v) ∈ critical m ν d ↔
      ∃ a, u ∈ block ν d false a ∧ v ∈ block ν d true a := by
  constructor
  · intro h
    obtain ⟨⟨a,i,j⟩,-,e⟩ := Finset.mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨a,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,
      Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩
  · rintro ⟨a,h₁,h₂⟩
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp h₂
    exact Finset.mem_image.mpr ⟨(a,i,j),Finset.mem_univ _,rfl⟩

theorem matched_lengths (h : Size m ν f d) {u v : Site m ν}
    (pair : (u,v) ∈ critical m ν d) :
    Travel (Edge f d) u v (length m ν f d) ∧
    ∀ n, Travel (Edge f d) u v n → length m ν f d ≤ n := by
  obtain ⟨a,h₁,h₂⟩ := (complete_blocks u v).mp pair
  obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp h₁
  obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp h₂
  refine ⟨realization h a i j,?_⟩
  rintro n ⟨π,es,et,w⟩
  by_cases short : n ≤ length m ν f d
  · exact (claim_A_9 h (a := a) (i := i) (j := j) w es et short).1.ge
  · omega

end OptimalInner.Attach
