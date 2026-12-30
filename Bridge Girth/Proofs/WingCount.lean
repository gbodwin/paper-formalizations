import Cross
set_option autoImplicit false
namespace Bridge.Clean.Fan
variable {X P V : Type} {s : Rows P V} {E : Edge P V} {t : List X}
  {f g h : X → P} {w : X → V} {a b c : P} {u v : V}

theorem wing.same (D : Board s t w f g h) (d : Plane E s)
    (l : wing E t w f g h c a b u) (r : wing E t w f g h c a b v) : u=v :=
  d.meet (l.1.ne D.fg) (l.1.use D.left) (l.1.flip.use D.right)
    (r.1.use D.left) (r.1.flip.use D.right)

def lastA (E : Edge P V) (t : List X) (w : X → V) (f g h : X → P) (c a b : P) :=
  ∀ u, wing E t w f g h c a b u → ∀ j v, wing E t w f g h c a j v → ¬ E a u v

def lastB (E : Edge P V) (t : List X) (w : X → V) (f g h : X → P) (c a b : P) :=
  ∀ u, wing E t w f g h c a b u → ∀ r v, wing E t w f g h c r b v → ¬ E b u v

theorem eitherLast (D : Board s t w f g h) (d : Plane E s) :
    lastA E t w f g h c a b ∨ lastB E t w f g h c a b := by
  apply Classical.or_iff_not_imp_left.mpr
  intro no u base r z right uz
  apply no
  intro u' base' j v left uv
  have := base.same D d base'
  subst u'
  exact noFork D d base left right uv uz

theorem turn.wings (l : turn E t w f g h c a b) : ∃ u, wing E t w f g h c a b u := by
  obtain ⟨x,y,u,q,p,r,e⟩ := l
  exact ⟨u,r,x,y,q,p,e⟩

theorem uniqueA (D : Board s t w f g h) (d : Plane E s) {j : P}
    (l : turn E t w f g h c a b) (r : turn E t w f g h c a j)
    (m : lastA E t w f g h c a b) (n : lastA E t w f g h c a j) : b=j := by
  obtain ⟨u,p⟩ := l.wings
  obtain ⟨v,q⟩ := r.wings
  apply Classical.byContradiction
  intro ne
  exact (d.sys.total (p.1.use D.left) (q.1.use D.left) (p.1.other q.1 D.left ne)).elim
    (m _ p _ _ q) (n _ q _ _ p)

theorem uniqueB (D : Board s t w f g h) (d : Plane E s) {j : P}
    (l : turn E t w f g h c a b) (r : turn E t w f g h c j b)
    (m : lastB E t w f g h c a b) (n : lastB E t w f g h c j b) : a=j := by
  obtain ⟨u,p⟩ := l.wings
  obtain ⟨v,q⟩ := r.wings
  apply Classical.byContradiction
  intro ne
  exact (d.sys.total (p.1.flip.use D.right) (q.1.flip.use D.right)
    (p.1.flip.other q.1.flip D.right ne)).elim (m _ p _ _ q) (n _ q _ _ p)

def arcs (E : Edge P V) (t : List X) (w : X → V) (f g h : X → P)
    (i j : X) := h i=h j ∧ turn E t w f g h (h i) (f i) (g j)

noncomputable def pairsIn (l : List X) (R : X → X → Prop) :=
  select (square l) (fun z => R z.1 z.2)

theorem arcBound {ps : List P} (D : Board s t w f g h) (d : Plane E s)
    (tr : Triangles ps t f g h) {l : List X} (lt : l ⊆ t) (nd : l.Nodup) :
    (pairsIn l (arcs E t w f g h)).length ≤ 2*l.length := by
  let S := pairsIn l (arcs E t w f g h)
  let L := fun z : X × X => lastA E t w f g h (h z.1) (f z.1) (g z.2)
  have ns : S.Nodup := sub.nodup (sqND nd)
  have first : count S L ≤ l.length := by
    apply cardMap (f := Prod.fst) (sub.nodup ns)
    · intro z m; exact (inSquare.mp (sel.mp (sel.mp m).1).1).1
    rintro ⟨i,j⟩ m ⟨u,v⟩ n eq
    change i=u at eq
    subst u
    obtain ⟨m₁,m₂⟩ := sel.mp m
    obtain ⟨n₁,n₂⟩ := sel.mp n
    obtain ⟨p,e,a⟩ := sel.mp m₁
    obtain ⟨q,r,b⟩ := sel.mp n₁
    have ge := uniqueA D d a b m₂ n₂
    exact Prod.ext rfl (tr.bc _ (lt (inSquare.mp p).2) _ (lt (inSquare.mp q).2)
      ge (e.symm.trans r))
  have second : count S (fun z => ¬ L z) ≤ l.length := by
    apply cardMap (f := Prod.snd) (sub.nodup ns)
    · intro z m; exact (inSquare.mp (sel.mp (sel.mp m).1).1).2
    rintro ⟨i,j⟩ m ⟨u,v⟩ n eq
    change j=v at eq
    subst v
    obtain ⟨m₁,m₂⟩ := sel.mp m
    obtain ⟨n₁,n₂⟩ := sel.mp n
    obtain ⟨p,e,a⟩ := sel.mp m₁
    obtain ⟨q,r,b⟩ := sel.mp n₁
    have m' := (eitherLast D d).resolve_left m₂
    have n' := (eitherLast D d).resolve_left n₂
    have he : h i = h u := e.trans r.symm
    have fe := uniqueB D d a (he.symm ▸ (show turn E t w f g h (h u) (f u) (g j) from b))
      m' (he.symm ▸ (show lastB E t w f g h (h u) (f u) (g j) from n'))
    exact Prod.ext (tr.ac _ (lt (inSquare.mp p).1) _ (lt (inSquare.mp q).1) fe he) rfl
  have := part S L
  change S.length ≤ _
  omega
end Bridge.Clean.Fan
