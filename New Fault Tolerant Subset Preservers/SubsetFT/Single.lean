import SubsetFT.Geometry
namespace SubsetFT
open Std Scale
variable {n : Nat} {d : Bool} {s t : Fin n} {f : Fault n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {G T R : Rel n} {w : Cost n A}

def General (d : Bool) (f : Fault n) := single d true f ∨ single d false f
def Mode (d : Bool) (G : Rel n) (w : Cost n A) :=
  (d = true → Forward G) ∧ (d = false → MetricSymm G w)

theorem lost (pos : Positive G w) (out : Out G T w s) (rel : Relevant G T w s t f) :
    ∃ u v, T u v ∧ ¬live f u v := by
  obtain ⟨_,q⟩ := rel.1
  obtain ⟨a,h⟩ := shortest pos (q.mono (cutSub _ _))
  apply Classical.byContradiction
  intro no
  exact rel.2 ⟨a,h,(out.2 h).mono (fun u v e =>
    ⟨e,Classical.byContradiction (fun hn => no ⟨u,v,e,hn⟩)⟩)⟩

theorem hardVertex (pos : Positive G w) (out : Out G T w s) (back : InTree G R w t)
    (simple : ∀ a, ¬ G a a) (mode : Mode d G w)
    {v} (h : Hard G T R w s t f v) : ∃ x, f = .vertex x := by
  have same : ∀ x y, Marker f x → Marker f y → x = y := by
    intro x y mx my
    cases d with
    | true => exact (dagMark pos out back (mode.1 rfl) h mx).trans (dagMark pos out back (mode.1 rfl) h my).symm
    | false => exact sameMarker pos out back (mode.2 rfl) h h mx my
  obtain ⟨u,z,e,l⟩ := lost pos out h.1
  have ne : u ≠ z := by intro eq; subst z; exact simple u (out.1 e)
  cases f with
  | ok => exact False.elim (l trivial)
  | vertex x => exact ⟨x,rfl⟩
  | edge x y =>
    have := same x y (edgeMarks x y).1 (edgeMarks x y).2
    simp [live] at l
    grind
  | pair x y =>
    have := same x y (pairMarks x y).1 (pairMarks x y).2
    subst y
    exact False.elim (l ⟨fun h => ne (h.1.trans h.2.symm),fun h => ne (h.1.trans h.2.symm)⟩)

theorem uniqueness (pos : Positive G w) (out : Out G T w s) (back : InTree G R w t)
    (simple : ∀ a, ¬ G a a) (mode : Mode d G w) :
    UniqueHard G T R w s t (General d) := by
  intro f g v _ _ h k
  obtain ⟨x,rfl⟩ := hardVertex pos out back simple mode h
  obtain ⟨y,rfl⟩ := hardVertex pos out back simple mode k
  apply congrArg Fault.vertex
  cases d with
  | true => exact (dagMark pos out back (mode.1 rfl) h (vertexMark x)).trans (dagMark pos out back (mode.1 rfl) k (vertexMark y)).symm
  | false => exact sameMarker pos out back (mode.2 rfl) h k (vertexMark x) (vertexMark y)

def queries (p : Fin n → Fin n) :=
  (List.finRange n).map Fault.vertex ++ (List.finRange n).map (fun v => Fault.edge (p v) v) ++
  (List.finRange n).map (fun v => Fault.pair (p v) v) ++
  (List.finRange n).map (fun v => Fault.pair v (p v))

theorem queryList (pos : Positive G w) {p : Fin n → Fin n}
    (out : Out G (tree G p) w s) (rel : Relevant G (tree G p) w s t f) :
    f ∈ queries p := by
  obtain ⟨_,v,⟨_,rfl⟩,h⟩ := lost pos out rel
  simp only [queries,List.mem_append,List.mem_map,List.mem_finRange,true_and]
  cases f with
  | ok => exact False.elim (h trivial)
  | vertex x => exact .inl (.inl (.inl ⟨x,rfl⟩))
  | edge x y =>
    simp [live] at h
    exact .inl (.inl (.inr ⟨v,by rw [h.1,h.2]⟩))
  | pair x y =>
    by_cases he : p v = x ∧ v = y
    · exact .inl (.inr ⟨v,by rw [he.1,he.2]⟩)
    · have k : p v = y ∧ v = x := Classical.byContradiction (fun hn => h ⟨he,hn⟩)
      exact .inr ⟨v,by rw [k.1,k.2]⟩

def onePair (s t : Fin n) : Rel n := fun u v => u = s ∧ v = t

/-- Corollary 20 and the acyclic reading of Theorem 32. A single subgraph
simultaneously handles no fault, one vertex fault and one edge fault. -/
theorem linear (pos : Positive G w) (simple : ∀ a, ¬G a a) (mode : Mode d G w)
    (s t : Fin n) :
    ∃ H, (d = false → Symm H) ∧ AtMost d H (7*n) ∧
      Preserves G H w (onePair s t) (General d) := by
  obtain ⟨p,out⟩ := makeTree pos s
  obtain ⟨q,back⟩ := makeReverse pos t
  let B := (List.finRange n).map (fun v => (p v,v)) ++ (List.finRange n).map (fun u => (u,q u))
  have ct : ∀ x y, tree G p x y → (x,y) ∈ B := by
    rintro x y ⟨_,rfl⟩
    exact List.mem_append_left _ (List.mem_map.mpr ⟨y,List.mem_finRange _,rfl⟩)
  have cr : ∀ x y, rev (tree (rev G) q) x y → (x,y) ∈ B := by
    rintro x y ⟨_,rfl⟩
    exact List.mem_append_right _ (List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩)
  obtain ⟨L,len,works⟩ := assemble (fs := queries p) out back pos ct cr
    (fun _ _ r => queryList pos out r) (uniqueness pos out back simple mode)
  let H : Rel n := fun x y => G x y ∧ ((x,y) ∈ L ∨ d = false ∧ (y,x) ∈ L)
  refine ⟨H,?_,⟨L,fun _ _ e => e.2,?_⟩,preserves_of_route (fun _ _ e => e.1) ?_⟩
  · intro hd u v e
    refine ⟨(mode.2 hd).1 e.1,?_⟩
    rcases e.2 with mem|⟨_,mem⟩
    · exact .inr ⟨hd,mem⟩
    · exact .inl mem
  · simp only [B,queries,List.length_append,List.length_map,List.length_finRange] at len
    omega
  · rintro f hf u v ⟨rfl,rfl⟩ b h
    obtain ⟨c,r,le⟩ := works f hf b h
    exact ⟨_,r.mono (fun _ _ e => ⟨⟨e.1.1,.inl e.1.2⟩,e.2⟩),le⟩

theorem corollary20 (pos : Positive G w) (simple : ∀ a, ¬G a a)
    (sym : MetricSymm G w) (s t : Fin n) :
    ∃ H, Symm H ∧ AtMost false H (7*n) ∧
      Preserves G H w (onePair s t) (General false) := by
  obtain ⟨H,h,k⟩ := linear pos simple (d := false) ⟨by simp,fun _ => sym⟩ s t
  exact ⟨H,h rfl,k⟩

theorem theorem32_dag (pos : Positive G w) (dag : Forward G) (s t : Fin n) :
    ∃ H, AtMost true H (7*n) ∧ Preserves G H w (onePair s t) (General true) := by
  obtain ⟨H,_,k⟩ := linear pos (fun _ e => Nat.lt_irrefl _ (dag e))
    (d := true) ⟨fun _ => dag,by simp⟩ s t
  exact ⟨H,k⟩
end SubsetFT
