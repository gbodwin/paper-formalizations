import SubsetFT.District
namespace SubsetFT.Sharp
open Rect Directed
variable {n a b L : Nat} {G R : Rel n} {s t x u v : Fin n} {p : Fin n → Fin n}
variable {dV : Bool} {B : Edges n}

theorem farReduce (L : Nat) (out : Out G (tree G p) (unit n) s) (back : InTree G R (unit n) t)
    (ct : ∀ i j, tree G p i j → (i,j) ∈ B) (cr : ∀ i j, R i j → (i,j) ∈ B)
    (rel : Relevant G (tree G p) (unit n) s t (fault p dV x)) :
    ∃ r : Request n, r.sound (corridor G s t p) (level G s) x ∧
      (r.len ≤ L → Within (cut G (fault p dV x)) (unit n) s t (level G s t + (L+2))) ∧
      ∀ U, r.stored (corridor G s t p) U →
        Supports G (unit n) s t (fault p dV x) (r.extra ++ U ++ B) := by
  let f := fault p dV x
  let T := tree G p
  let C := cut G f
  let H := cut (keep G B) f
  let J := corridor G s t p
  have hx := belongs (positive G) out rel
  obtain ⟨b,sx,xt,st⟩ := onPath hx
  let a := level G s x
  let P := fun y => Ready G T s y f a
  let Q := fun y => Rear G R y t f b
  have sub : Sub J C := by
    intro i j e
    refine ⟨e.1,Classical.byContradiction (fun no => ?_)⟩
    rcases atHead p dV x i j no with rfl|rfl
    · exact e.2.1 hx
    · exact e.2.2 hx
  obtain ⟨_,z⟩ := rel.1
  obtain ⟨_,h⟩ := shortest (positive _) z
  have left : ∀ y, P y → ∃ d, Walk H (unit n) s y d ∧ d ≤ a ∧
      ∀ k, Walk C (unit n) s y k → d ≤ k := by
    rintro y ⟨d,k,le,q⟩
    exact ⟨_,q.mono (fun _ _ e => ⟨⟨out.1 e.1,ct _ _ e.1⟩,e.2⟩),le,
      fun _ w => k.2 (w.mono (cutSub _ _))⟩
  obtain ⟨u,i,c,u₁,u₂,l,r,le,il⟩ := clipped P H left h.1
  have right : ∀ y, Q y → ∃ d, Walk (rev H) (unit n) t y d ∧ d ≤ b ∧
      ∀ k, Walk (rev (avoid C P)) (unit n) t y k → d ≤ k := by
    rintro y ⟨d,k,lim,q⟩
    have q' : Walk H (unit n) y t d :=
      q.mono (fun _ _ e => ⟨⟨back.1 e.1,cr _ _ e.1⟩,e.2⟩)
    exact ⟨_,q'.flip,lim,fun _ w => k.2 (w.flip.mono (fun _ _ e => e.1.1))⟩
  obtain ⟨v,j,m,v₂,v₁,r',q,le',jl⟩ := clipped Q (rev H) right r.flip
  have mid : Walk J (unit n) u v m := by
    apply q.flip.mono
    intro y z e
    have avoidX := e.1.1.2
    refine ⟨e.1.1.1,offSpine out back sx xt st ?_ e.1.2.1 e.2.2,
      offSpine out back sx xt st ?_ e.1.2.2 e.2.1⟩
    · intro eq; subst dV; exact avoidX.1
    · intro eq; subst dV; exact avoidX.2
  let X : Edges n := [(u₁,u₂),(v₁,v₂)]
  have sides : ∀ U : Edges n, let K := cut (keep G (X ++ U ++ B)) f
      Walk K (unit n) s u i ∧ Walk K (unit n) v t j := by
    intro U K
    have base : Sub H K :=
      fun _ _ e => ⟨⟨e.1.1,List.mem_append_right _ e.1.2⟩,e.2⟩
    constructor
    · apply l.mono
      rintro y z (e|⟨e,rfl,rfl⟩)
      · exact base e
      · exact ⟨⟨e.1,by simp [X]⟩,e.2⟩
    · apply r'.flip.mono
      rintro y z (e|⟨e,rfl,rfl⟩)
      · exact base e
      · exact ⟨⟨e.1.1,by simp [X]⟩,e.1.2⟩
  have lc := (sides []).1.mono (G := C) (fun _ _ e => ⟨e.1.1,e.2⟩)
  have rc := (sides []).2.mono (G := C) (fun _ _ e => ⟨e.1.1,e.2⟩)
  refine ⟨⟨u,v,m,X⟩,⟨Nat.le_refl _,⟨mid,?_⟩,range_bound (fun _ _ e => e.1) st
    (lc.mono (cutSub _ _)) (rc.mono (cutSub _ _)) il jl⟩,?_,?_⟩
  · intro d p'
    have := h.2 ((lc.append (p'.mono sub)).append rc)
    change m ≤ d
    omega
  · intro small
    change m ≤ L at small
    rw [rank st]
    exact ⟨_,(lc.append (mid.mono sub)).append rc,by unfold a at il;omega⟩
  · rintro U w k ⟨_,p',lim⟩
    have w' : Walk (cut (keep G (X ++ U ++ B)) f) (unit n) u v m :=
      w.mono (fun _ _ e => ⟨⟨(sub e.1).1,List.mem_append_left _
        (List.mem_append_right _ e.2)⟩,(sub e.1).2⟩)
    have := h.2 p'
    exact ⟨_,((sides U).1.append w').append (sides U).2,by omega⟩
end SubsetFT.Sharp
