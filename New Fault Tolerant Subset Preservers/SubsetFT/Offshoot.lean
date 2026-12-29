import SubsetFT.Crossing
namespace SubsetFT.Select
open Review Directed Std Scale
variable {n : Nat} {s t u v x y z : Fin n} {G R : Rel n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {p : Fin n → Fin n} {k l : Hit.V n}

/-- x is a lowest common ancestor of t and z. -/
def LCA (B : Rel n) (x t z : Fin n) :=
  B x t ∧ B x z ∧ ∀ v, B v t → B v z → B v x

def Next (B : Rel n) (x y z : Fin n) :=
  B x y ∧ x ≠ y ∧ B y z ∧ ∀ v, B x v → B v y → v = x ∨ v = y

theorem changed (un : Unique G w) (out : Out G (tree G p) w s)
    (orig : Pick G w s t l) (now : Pick (cut G (.vertex x)) w s t k) (ne : l ≠ k) :
    Relevant G (tree G p) w s t (.vertex x) := by
  obtain ⟨a,q,m⟩ := now
  refine ⟨⟨_,m.1⟩,?_⟩
  rintro ⟨b,h,r⟩
  have z : Walk (cut G (.vertex x)) w s t b := r.mono (fun _ _ e => ⟨out.1 e.1,e.2⟩)
  obtain ⟨j,f⟩ := walk_to_list z
  have eq := only un (H := G) (fun _ _ e => e) orig ⟨_,changeGraph (cutSub _ _) f,h⟩
  exact ne (eq.trans (only un (cutSub _ _) ⟨_,f,z,fun _ u => h.2 (u.mono (cutSub _ _))⟩ ⟨_,q,m⟩))

theorem observation17 (pos : Positive G w) (un : Unique G w) (out : Out G (tree G p) w s)
    (orig : Pick G w s t l) (now : Pick (cut G (.vertex x)) w s t k) (ne : l ≠ k)
    (next : Next (Below G w s p) x y z) (mem : ¬ LCA (Below G w s p) x t z) :
    Below G w s p y t := by
  have xt := belongs (dV := true) pos out (changed un out orig now ne)
  apply Classical.byContradiction
  intro bad
  apply mem
  refine ⟨xt,next.1.trans next.2.2.1,?_⟩
  intro v vt vz
  rcases vz.compare next.2.2.1 with vy|yv
  · rcases next.1.compare vy with xv|vx
    · rcases next.2.2.2 _ xv vy with rfl|rfl
      · exact next.1.self
      exact False.elim (bad vt)
    exact vx
  exact False.elim (bad (yv.trans vt))

theorem lemma18 (pos : Positive G w) (sym : MetricSymm G w)
    (out : Out G (tree G p) w s) (back : InTree G R w t)
    (xy : Below G w s p x y) (ne : x ≠ y) (yt : Below G w s p y t)
    (now : Pick (cut G (.vertex x)) w s t k) :
    let B := Below G w s p
    Split G (tree G p) R w s t x (fun i => ¬B x i) (B y)
      (fun i => B x i ∧ ¬B y i ∧ i ≠ x) := by
  obtain ⟨a,_,m⟩ := now
  have ns : s ≠ x := by
    intro eq
    have q := m.1.flip
    cases q with
    | nil => exact ne (antisymm pos xy (eq ▸ yt))
    | step _ e => exact e.2.1 eq
  apply splitPath (atRoot pos ns) _ (fun _ h k => h (xy.trans k))
    (fun _ _ e h k => ⟨Classical.byContradiction h,k,e.2.2⟩) out.1 back.1
    (fun _ _ h q => viaBefore pos out h q) _ m
  · exact yt
  intro i d h q
  apply Classical.byContradiction
  intro no
  obtain ⟨_,_,ix,xt,it,_⟩ := obstruct pos back.1 (fun a => back.2 a) no ⟨_,q⟩ (vertexMark x)
  exact ne (fork pos sym xy h yt ix xt it)

theorem lca_unique (pos : Positive G w) (a : LCA (Below G w s p) x t z)
    (b : LCA (Below G w s p) y t z) : x = y :=
  antisymm pos (b.2.2 _ a.1 a.2.1) (a.2.2 _ b.1 b.2.1)

end SubsetFT.Select
