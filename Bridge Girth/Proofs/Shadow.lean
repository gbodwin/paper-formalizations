import FanCount
set_option autoImplicit false
namespace Bridge.Clean.Fan
variable {X P V : Type} {s : Rows P V} {E : Edge P V} {t : List X}
  {f g h : X → P} {w : X → V} {ps : List P} {r : Nat}

noncomputable def link (t : List X) (f g h : X → P) (ps : List P) (c : P) :=
  select (square ps) (fun z => shadow t f g h c z.1 z.2)

/-- A tripartite packing. The three classes are disjoint copies of ps.
These fields refer only to lists and functions, independent of paths. -/
structure Triangles (ps : List P) (t : List X) (f g h : X → P) : Prop where
  labels : ps.Nodup
  nd : t.Nodup
  mem : ∀ i ∈ t, f i ∈ ps ∧ g i ∈ ps ∧ h i ∈ ps
  ab : ∀ i ∈ t, ∀ j ∈ t, f i = f j → g i = g j → i=j
  ac : ∀ i ∈ t, ∀ j ∈ t, f i = f j → h i = h j → i=j
  bc : ∀ i ∈ t, ∀ j ∈ t, g i = g j → h i = h j → i=j

theorem Triangles.cap (tr : Triangles ps t f g h) : t.length ≤ ps.length*ps.length := by
  rw [← sqLength]
  apply cardMap (f := fun i => (f i,g i)) tr.nd
  · intro i m
    exact inSquare.mpr ⟨(tr.mem i m).1,(tr.mem i m).2.1⟩
  intro i a j b e
  exact tr.ab i a j b (Prod.mk.inj e).1 (Prod.mk.inj e).2

theorem Board.tris (D : Board s t w f g h) (d : Plane E s) (nd : ps.Nodup)
    (fit : ∀ z ∈ s, z.1 ∈ ps) (nt : t.Nodup) : Triangles ps t f g h := by
  refine ⟨nd,nt,?_,fun _ a _ b => D.left.unique D.right D.fg d a b,fun _ a _ b => D.left.unique D.top D.fh d a b,
    fun _ a _ b => D.right.unique D.top D.gh d a b⟩
  intro i m
  exact ⟨fit (f i,_) (D.left.mem _ m),fit (g i,_) (D.right.mem _ m),fit (h i,_) (D.top.mem _ m)⟩

theorem linkBound (D : Board s t w f g h) (d : Plane E s) (tr : Triangles ps t f g h)
    (lo : 4 ≤ r) (hi : 16*ps.length ≤ r*r) (c : P) :
    (link t f g h ps c).length ≤ ps.length + 2*(r*ps.length) := by
  let core := (select t (fun i => h i=c)).map (fun i => (f i,g i))
  let A := faces E t w f g h c ps
  let B := faces E t w g f h c ps
  have le : (link t f g h ps c).length ≤ (core ++ A ++ B.map Prod.swap).length := by
    apply (sub.nodup (sqND tr.labels)).length_le_of_subset
    rintro ⟨a,b⟩ m
    obtain ⟨mem,z⟩ := sel.mp m
    apply List.mem_append.mpr
    rcases classify D d z with ⟨i,mi,l,p,q⟩|u|u
    · exact .inl (List.mem_append.mpr (.inl
        (List.mem_map.mpr ⟨i,sel.mpr ⟨mi,q⟩,Prod.ext l p⟩)))
    · exact .inl (List.mem_append.mpr (.inr (sel.mpr ⟨mem,u⟩)))
    exact .inr (List.mem_map.mpr ⟨(b,a),sel.mpr ⟨inSquare.mpr (inSquare.mp mem).symm,u⟩,rfl⟩)
  have small : core.length ≤ ps.length := by
    unfold core
    rw [List.length_map]
    apply cardMap (f := f) (sub.nodup tr.nd)
    · intro i mi; exact (tr.mem i (sel.mp mi).1).1
    intro i mi j mj e
    exact tr.ac _ (sel.mp mi).1 _ (sel.mp mj).1 e ((sel.mp mi).2.trans (sel.mp mj).2.symm)
  have x : A.length ≤ r*ps.length := faceBound D d tr.labels lo hi c
  have y : B.length ≤ r*ps.length := faceBound D.flip d tr.labels lo hi c
  rw [List.length_append,List.length_append,List.length_map Prod.swap] at le
  omega

end Bridge.Clean.Fan
