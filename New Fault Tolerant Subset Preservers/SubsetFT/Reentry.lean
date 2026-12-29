import SubsetFT.InsideLong
namespace SubsetFT.Path
open Directed Sharp Rect Scale Std
variable {n : Nat} {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {s t x y u v : Fin n} {G : Rel n} {p : Fin n → Fin n}
variable {a b c : A} {w : Cost n A} {H : Edges n} {X S W : Hit.V n}

namespace Plan
variable {F : Plan n A} {Z : Edges n}
noncomputable abbrev area (F : Plan n A) (y : Fin n) := branch F.G F.w F.s F.p y
def aux (F : Plan n A) (y t : Fin n) :=
  avoid F.G (fun i => F.anc y i ∧ F.anc i t)

theorem exterior (t : Fin n) (outside : ¬F.anc y v) (q : Walk F.G F.w F.s v a) :
    Within (F.aux y t) F.w F.s v a := by
  obtain ⟨_,k⟩ := shortest F.pos q
  refine ⟨_,?_,k.2 q⟩
  apply Classical.byContradiction
  intro no
  have p := F.out.2 k
  clear q
  induction p with
  | nil => exact no .nil
  | @step i j d p e ih =>
    have ki : Best F.G F.w F.s i d :=
      ⟨p.mono F.out.1,fun _ r => (shift _ _ _).mp (k.2 (.step r e.1))⟩
    have hi : ¬F.anc y i := fun h => outside (h.trans
      ⟨d,_,ki,.step .nil e,by rw [zero_add];exact k⟩)
    apply ih hi ki
    intro r
    exact no (.step r ⟨e.1,fun h => hi h.1,fun h => outside h.1⟩)

theorem reentry (F : Plan n A) (y t : Fin n) :
    ∃ D : Edges n, D.length ≤ (F.area y).length ∧
      ∀ x, F.anc y x → F.anc x t → ∀ v a, Walk (F.aux y t) F.w F.s v a →
        Within (F.store x D) F.w F.s v a := by
  let J := F.aux y t
  have pos : Positive J F.w := fun _ _ e => F.pos e.1
  obtain ⟨p,out⟩ := makeTree pos F.s
  let D := (F.area y).map fun i => (p i,i)
  refine ⟨D,by simp [D],?_⟩
  intro x yx xt v a w
  have sub : Sub J (F.C x) := fun _ _ e =>
    ⟨e.1,fun eq => e.2.1 (eq.symm ▸ And.intro yx xt),fun eq => e.2.2 (eq.symm ▸ And.intro yx xt)⟩
  obtain ⟨b,best⟩ := shortest pos w
  suffices Within (F.store x D) F.w F.s v b by
    obtain ⟨_,q,k⟩ := this
    exact ⟨_,q,le_trans k (best.2 w)⟩
  have q := out.2 best
  clear best w
  induction q with
  | nil => exact ⟨_,.nil,le_refl _⟩
  | @step i j d q e ih =>
    by_cases hj : F.anc y j
    · obtain ⟨_,r,k⟩ := ih
      exact ⟨_,.step r ⟨⟨e.1.1,List.mem_append_left _ (List.mem_map.mpr
        ⟨j,member_branch.mpr hj,by rw [e.2]⟩)⟩,(sub e.1).2⟩,(shift _ _ _).mpr k⟩
    exact easy (fun xj => hj (yx.trans xj)) ((Walk.step q e).mono (fun _ _ f => sub f.1))

theorem dichotomy (y : Fin n) (l : Walk F.G F.w F.s u a) (m : Walk (F.J t) F.w u v b) :
    Walk (inside (F.J t) (F.area y)) F.w u v b ∨ Within (F.aux y t) F.w F.s v (a+b) := by
  have sub : Sub (F.J t) (F.aux y t) := fun _ _ e =>
    ⟨e.1,fun h => e.2.1 h.2,fun h => e.2.2 h.2⟩
  induction m with
  | nil => exact .inl .nil
  | @step i j d q e ih =>
    rw [← assoc]
    have reach := l.append (q.mono (G := F.G) (fun _ _ e => e.1))
    by_cases hj : F.anc y j
    · have extend : Within (F.aux y t) F.w F.s i (a+d) →
          Within (F.aux y t) F.w F.s j (a+d+F.w i j) := by
        rintro ⟨_,r,k⟩
        exact ⟨_,.step r (sub e),(shift _ _ _).mpr k⟩
      by_cases hi : F.anc y i
      · exact Or.imp (fun w => .step w ⟨e,member_branch.mpr hi,member_branch.mpr hj⟩) extend ih
      exact .inr (extend (exterior t hi reach))
    exact .inr (exterior t hj (.step reach e.1))
end Plan
end SubsetFT.Path
