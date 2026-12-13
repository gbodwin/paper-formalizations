import OnlineReachabilityPreservers.WindowArcOrder

/-! A weighted count of direct paths using the widths of chosen returns. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.LastArc
open Finset Detour OrderedExpansion NarrowBudget HalfCrossing AllCrossings
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Fin p → List (Fin n)}
  {i j a c b : Fin p} {x y z w u v t m : Fin n}
open scoped Classical

/-- Direct labels of triangles at y with a crossing first side on i. -/
noncomputable def directs (src rows : Fin p → List (Fin n)) (W : ℕ) (i : Fin p) (y : Fin n) :=
  univ.filter fun a => ∃ j x z, Exposed src rows W i j a x y z

/-- The possible direct labels at position q on i meet i strictly before q. -/
noncomputable def earlierLinks (src rows : Fin p → List (Fin n)) (i : Fin p) (q : ℕ) :=
  univ.filter fun a => a ≠ i ∧ ∃ x ∈ rows i, x ∈ rows a ∧ (src i).idxOf x < q

def width (path : List (Fin n)) (land : Fin n → Fin n) (y : Fin n) :=
  path.idxOf y - path.idxOf (land y)

variable (base : Support src rows 6) (land : Fin n → Fin n)
    (H : ∀ y ∈ rows i, Window src rows i y (land y))

include base H in
/-- Every position of i can be charged at most once per earlier
partner, even when the charged return traverses several blocks. -/
theorem volume :
    ∑ y ∈ (rows i).toFinset, width (src i) land y * (directs src rows W i y).card ≤
      ∑ q ∈ range (src i).length, (earlierLinks src rows i q).card := by
  let span (y : Fin n) := Ioc ((src i).idxOf (land y)) ((src i).idxOf y)
  let cells (y : Fin n) := span y ×ˢ directs src rows W i y
  have pair : ((rows i).toFinset : Set (Fin n)).PairwiseDisjoint cells := by
    intro y hy u hu ne
    have left := H y (List.mem_toFinset.mp hy)
    have right := H u (List.mem_toFinset.mp hu)
    refine disjoint_left.mpr ?_
    rintro ⟨q,a⟩ yq uq
    obtain ⟨ym,ya⟩ := mem_product.mp yq
    obtain ⟨um,ua⟩ := mem_product.mp uq
    obtain ⟨j,x,z,s⟩ := (mem_filter.mp ya).2
    obtain ⟨c,w,v,r⟩ := (mem_filter.mp ua).2
    have yI := mem_Ioc.mp ym
    have uI := mem_Ioc.mp um
    exact ne (recover base s r left right
      ⟨left.back.1,right.back.2.1,yI.1.trans_le uI.2⟩
      ⟨right.back.1,left.back.2.1,uI.1.trans_le yI.2⟩).2.1
  let byIndex (q : ℕ) := ({q} : Finset ℕ) ×ˢ earlierLinks src rows i q
  have incl : ((rows i).toFinset.biUnion cells) ⊆ (range (src i).length).biUnion byIndex := by
    rintro ⟨q,a⟩ hit
    obtain ⟨y,hy,on⟩ := mem_biUnion.mp hit
    obtain ⟨inside,link⟩ := mem_product.mp on
    obtain ⟨j,x,z,s⟩ := (mem_filter.mp link).2
    have win := H y (List.mem_toFinset.mp hy)
    obtain ⟨lo,hi⟩ := mem_Ioc.mp inside
    have qlt : q < (src i).length :=
      hi.trans_lt (List.idxOf_lt_length_iff.mpr win.back.2.1)
    exact mem_biUnion.mpr ⟨q,mem_range.mpr qlt,mem_product.mpr ⟨mem_singleton_self q,
      mem_filter.mpr ⟨mem_univ _,s.1.1.ai,x,s.1.1.first.1,s.1.1.direct.1,
        (landing_after base s win).2.2.trans lo⟩⟩⟩
  have bound := (card_le_card incl).trans card_biUnion_le
  rw [card_biUnion pair] at bound
  simpa only [cells,span,byIndex,card_product,Nat.card_Ioc,card_singleton,one_mul,width] using bound

end OnlineReachabilityPreservers.LastArc
