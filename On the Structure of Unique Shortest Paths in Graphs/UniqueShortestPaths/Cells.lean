import UniqueShortestPaths.Intervals

/-! A partition by vertex points, open intervals and open disks. -/
noncomputable section
namespace UniqueShortestPaths.Pairing
open Surface Topology Set
open scoped Classical
variable {J V : Type*} {P Q : J → Path V}

open scoped unitInterval
variable (b : Pairing P Q) [Finite J]

def face (i : J ⊕ J) := b.scheme.fan 1 (homeFlag i)

theorem face_iff (i : J ⊕ J) (f : Flag P Q) (t : Tri) :
    b.scheme.put f t ∈ range (b.face i).interior ↔ 0 < t.val 0 ∧ owner f.1 = i :=
  (b.scheme.star 1 _ f t).trans (and_congr_right fun _ => b.face_orbit i f)

theorem face_embed (i : J ⊕ J) : IsOpenEmbedding (b.face i).interior :=
  b.scheme.chartEmbedding 1 _

def openEdge (d : Dart P) := b.edge (.inl d) '' innerSeg

omit [Finite J] in
theorem as_side (t : Tri) (h : t.val 0 = 0) :
    ∃ r, t = sidePt r := by
  let r : I := ⟨t.val 1,nn t _,bound t _⟩
  refine ⟨r,Frame.ext 1 ?_ ?_ ?_⟩
  · exact h.trans (side_zero r).symm
  · exact (side_one r).symm
  change t.val 2 = (sidePt r).val 2
  rw [side_two]
  change t.val 2 = 1 - t.val 1
  have ht := Surface.total t
  rw [Fin.sum_univ_three] at ht
  linarith

omit [Finite J] in
theorem choose_edge (d : Both P Q) : b.edge (.inl (b.edgeId d)) = b.edge d := by
  cases d with
  | inl => rfl
  | inr d => simpa [edgeId] using b.opposite_edge (b.glue.symm d)

omit [Finite J] in
theorem edge_iff (d : Dart P) (f : Flag P Q) (t : Tri) :
    b.scheme.put f t ∈ b.openEdge d ↔ t.val 0 = 0 ∧ 0 < t.val 1 ∧ b.edgeId f.1 = d := by
  constructor
  · rintro ⟨z,hz,he⟩
    obtain ⟨v,r,rfl⟩ := signed_full z
    rw [edge_eq] at he
    obtain ⟨rfl,h⟩ := (b.scheme.put_eq _ _ _ _).mp he
    have hr := (inner_signed _ _).mp hz
    exact ⟨side_zero _,by rwa [side_one],(b.keep_edge hr h).1.symm⟩
  rintro ⟨h,hp,rfl⟩
  obtain ⟨r,rfl⟩ := as_side t h
  rw [side_one] at hp
  refine ⟨signed f.2 r,(inner_signed _ _).mpr hp,?_⟩
  rw [choose_edge,edge_eq]

theorem vertex_iff (v : b.Vertex) (f : Flag P Q) (t : Tri) :
    b.scheme.put f t = b.pointOf v ↔
    t.val 0 = 0 ∧ t.val 1 = 0 ∧ b.vertex (cornerAt f) = v := by
  constructor
  · intro e
    induction v using Quotient.inductionOn with | _ c =>
    have he := ((b.scheme.put_eq f ((base P Q).symm c,false) t (sidePt 0)).mp e).1
    subst t
    rw [recover] at e
    exact ⟨side_zero _,by simp,b.faithful e⟩
  rintro ⟨h,h',rfl⟩
  obtain ⟨r,rfl⟩ := as_side t h
  rw [side_one] at h'
  obtain rfl : r = 0 := Subtype.ext h'
  exact b.recover f

abbrev Cell := (J ⊕ J) ⊕ Dart P ⊕ b.Vertex

def cell : b.Cell → Set b.scheme.Space
  | .inl i => range (b.face i).interior
  | .inr (.inl d) => b.openEdge d
  | .inr (.inr v) => {b.pointOf v}

theorem partition (z : b.scheme.Space) : ∃! c, z ∈ b.cell c := by
  obtain ⟨f,t,rfl⟩ := b.scheme.cover z
  have spec (c : b.Cell) : b.scheme.put f t ∈ b.cell c ↔
      c = if 0 < t.val 0 then .inl (owner f.1) else
        if 0 < t.val 1 then .inr (.inl (b.edgeId f.1)) else
          .inr (.inr (b.vertex (cornerAt f))) := by
    have h := nn t 0
    have k := nn t 1
    rcases c with i|d|v <;> simp only [cell,face_iff,edge_iff,mem_singleton_iff,vertex_iff] <;>
      split_ifs <;> simp <;> grind
  exact ⟨_,(spec _).mpr rfl,fun c h => (spec c).mp h⟩

end UniqueShortestPaths.Pairing
