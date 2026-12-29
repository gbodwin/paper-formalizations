import SubsetFT.OrderFree
namespace SubsetFT.Unlabelled
open Std Scale
variable {n : Nat} {s t v : Fin n} {G T R : Rel n} {f : Fault n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}

theorem easy (pos : Positive G w) (out : Out G T w s) (back : InTree G R w t)
    (dag : DAG G) (h : Hard G T R w s t f v) : False := by
  have mark : ∀ x, Marker f x → x = v := by
    intro x mx
    obtain ⟨_,_,_,q,_⟩ := obstruct pos out.1 (fun k => out.2 k) h.2.2.2.1 h.2.1 mx
    obtain ⟨_,_,r,_⟩ := obstruct pos back.1 (fun k => back.2 k) h.2.2.2.2 h.2.2.1 mx
    exact anti dag (reach q.1) (reach r.1)
  obtain ⟨i,j,e,l⟩ := lost pos out h.1
  have ne : i ≠ j := by rintro rfl; exact dag (out.1 e) ⟨_,.nil⟩
  cases f with
  | ok => exact l trivial
  | vertex x =>
    have := mark x (vertexMark x)
    subst v
    obtain ⟨_,q⟩ := h.2.1
    cases q with
    | nil => exact h.2.2.2.1 ⟨0,⟨.nil,fun _ r => r.ge pos⟩,.nil⟩
    | step _ e => exact e.2.2 rfl
  | edge x y =>
    have eq := (mark x (edgeMarks x y).1).trans (mark y (edgeMarks x y).2).symm
    simp [live] at l
    exact ne (l.1.trans (eq.trans l.2.symm))
  | pair x y =>
    have eq := (mark x (pairMarks x y).1).trans (mark y (pairMarks x y).2).symm
    subst y
    exact l ⟨fun a => ne (a.1.trans a.2.symm),fun a => ne (a.1.trans a.2.symm)⟩
theorem dagBridge (pos : Positive G w) (out : Out G T w s) (back : InTree G R w t)
    (ord : DAG G) {B : Edges n}
    (ct : ∀ x y, T x y → (x,y) ∈ B) (cr : ∀ x y, R x y → (x,y) ∈ B)
    (f : Fault n) : ∃ e, Supports G w s t f (e::B) := by
  by_cases h : Relevant G T w s t f
  · obtain ⟨p,hp⟩ := makeTree (G := cut G f) (w := w) (fun _ _ e => pos e.1) s
    exact repair out back pos ct cr h (p := p) (fun _ k => False.elim (easy pos out back ord k)) hp
  · refine ⟨(s,s),?_⟩
    rintro b ⟨d,z,k⟩
    have via : Via G T w s t f := Classical.byContradiction (fun hn => h ⟨⟨_,z⟩,hn⟩)
    obtain ⟨c,r,hc⟩ := via.route z out.1 (L := (s,s)::B)
      (fun x y e => List.mem_cons_of_mem _ (ct x y e))
    exact ⟨_,r,le_trans hc k⟩

theorem few (nn : Nonnegative G w) (dag : DAG G) (s t : Fin n)
    (F : Fault n → Prop) (m : Nat)
    (requests : ∀ p : Fin n → Fin n, ∃ fs : List (Fault n), fs.length ≤ m ∧
       ∀ f, F f → f ∈ queries p → f ∈ fs) :
    ∃ H, AtMost true H (2*n+m) ∧ Preserves G H w (onePair s t) F := by
  have pos : Positive G (refineCost w) := fun _ _ e h => Nat.not_succ_le_zero 0 (h.2 (nn e))
  obtain ⟨p,out⟩ := makeTree pos s
  obtain ⟨q,back⟩ := makeReverse pos t
  let B := (List.finRange n).map (fun v => (p v,v)) ++ (List.finRange n).map (fun u => (u,q u))
  have ct : ∀ x y, tree G p x y → (x,y) ∈ B := by
    rintro x y ⟨_,rfl⟩
    exact List.mem_append_left _ (List.mem_map.mpr ⟨y,List.mem_finRange _,rfl⟩)
  have cr : ∀ x y, rev (tree (rev G) q) x y → (x,y) ∈ B := by
    rintro x y ⟨_,rfl⟩
    exact List.mem_append_right _ (List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩)
  obtain ⟨fs,len,ok⟩ := requests p
  let add := fun f => Classical.choose (dagBridge pos out back dag ct cr f)
  let L := fs.map add ++ B
  refine ⟨keep G L,⟨L,fun _ _ e => .inl e.2,by simp [L,B];omega⟩,
    Preserves.drop (preserves_of_route (fun _ _ e => e.1) ?_)⟩
  rintro f hf s t ⟨rfl,rfl⟩ b ⟨d,z,le⟩
  by_cases h : Relevant G (tree G p) (refineCost w) s t f
  · apply (Classical.choose_spec (dagBridge pos out back dag ct cr f)).more _ b ⟨d,z,le⟩
    intro e he
    rcases List.mem_cons.mp he with rfl|g
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨f,ok f hf (queryList pos out h),rfl⟩)
    exact List.mem_append_right _ g
  have via : Via G (tree G p) (refineCost w) s t f :=
    Classical.byContradiction (fun hn => h ⟨⟨_,z⟩,hn⟩)
  obtain ⟨c,r,hc⟩ := via.route z out.1 (L:=L) (fun x y e => List.mem_append_right _ (ct x y e))
  exact ⟨_,r,le_trans hc le⟩

theorem theorem32 (nn : Nonnegative G w) (dag : DAG G) (s t : Fin n) :
    ∃ H, AtMost true H (3*n) ∧ Preserves G H w (onePair s t) (single true true) := by
  rw [show 3*n = 2*n+n by omega]
  apply few nn dag
  intro p
  refine ⟨(List.finRange n).map Fault.vertex,by simp,?_⟩
  intro f hf h
  cases f <;> simp [single,queries] at *

theorem joint (nn : Nonnegative G w) (dag : DAG G) (s t : Fin n) :
    ∃ H, AtMost true H (4*n) ∧ Preserves G H w (onePair s t) (General true) := by
  rw [show 4*n = 2*n+2*n by omega]
  apply few nn dag
  intro p
  refine ⟨(List.finRange n).map Fault.vertex ++ (List.finRange n).map (fun v => Fault.edge (p v) v),
    by simp;omega,?_⟩
  intro f hf h
  cases f <;> simp [General,single,queries] at * <;> assumption
end SubsetFT.Unlabelled
