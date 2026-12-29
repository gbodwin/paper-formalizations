import SubsetFT.SlopeBound
namespace SubsetFT.Unlabelled
open Std Scale Select Rect
variable {n : Nat} {s t x u v : Fin n} {G T R : Rel n}
def Reach (G : Rel n) (x y : Fin n) := ∃ d, Walk G (unit n) x y d
def DAG (G : Rel n) := ∀ ⦃a b⦄, G a b → ¬ Reach G b a
def After (G : Rel n) (x y : Fin n) := Reach G x y ∧ x ≠ y

theorem join (h : Reach G x u) (e : G u v) : Reach G x v :=
  h.elim fun _ q => ⟨_,.step q e⟩
theorem anti (dag : DAG G) (h : Reach G x u) (g : Reach G u x) : x = u := by
  obtain ⟨_,q⟩ := g
  cases q with
  | nil => rfl
  | step p e => obtain ⟨_,a⟩ := h;exact False.elim (dag e ⟨_,a.append p⟩)

noncomputable def predList (G : Rel n) (y : Fin n) := by
  classical
  exact (List.finRange n).filter (fun x => decide (Reach G x y))
noncomputable def rank (G : Rel n) (y : Fin n) := (predList G y).length

theorem mem {a b : Fin n} : a ∈ predList G b ↔ Reach G a b := by simp [predList]

theorem strict (dag : DAG G) (e : G u v) : rank G u < rank G v := by
  have nd : (v :: predList G u).Nodup := List.nodup_cons.mpr
    ⟨fun h => dag e (mem.mp h),List.Pairwise.filter _ (List.nodup_finRange _)⟩
  have sub : (v :: predList G u) ⊆ predList G v := by
    intro a h
    apply mem.mpr
    rcases List.mem_cons.mp h with rfl|k
    · exact ⟨_,.nil⟩
    exact join (mem.mp k) e
  exact nd.length_le_of_subset sub

variable {A : Type} [Zero A] [Add A] {w : Cost n A} {a : A}
theorem reach (q : Walk G w u v a) : Reach G u v := by
  induction q with
  | nil => exact ⟨_,.nil⟩
  | step _ e ih => exact join ih e

theorem survives (dag : DAG G) (h : After G x u) (sub : Sub R G) (q : Walk R w u v a) :
    Walk (cut R (.vertex x)) w u v a := by
  suffices After G x v ∧ Walk (cut R (.vertex x)) w u v a from this.2
  induction q with
  | nil => exact ⟨h,.nil⟩
  | @step i j _ _ e ih =>
    have ne : j ≠ x := by rintro rfl;exact dag (sub e) ih.1.1
    exact ⟨⟨join ih.1.1 (sub e),Ne.symm ne⟩,.step ih.2 ⟨e,Ne.symm ih.1.2,ne⟩⟩

variable [LE A] [Scale A]
theorem ends (pos : Positive G w)
    (rel : Relevant G T w s t (.vertex x)) : s ≠ x ∧ t ≠ x := by
  obtain ⟨⟨_,q⟩,bad⟩ := rel
  have fix : ∀ {i d}, Walk (cut G (.vertex x)) w s i d → s = x → s = i := by
    intro i d z
    induction z with
    | nil => exact fun _ => rfl
    | step _ e ih => exact fun h => False.elim (e.2.1 ((ih h).symm.trans h))
  have ne : s ≠ t := by
    rintro rfl
    exact bad ⟨0,⟨.nil,fun _ r => r.ge pos⟩,.nil⟩
  refine ⟨fun h => ne (fix q h),?_⟩
  cases q with
  | nil => exact False.elim (ne rfl)
  | step _ e => exact e.2.2

/-- Lines 922–928. The suffix condition holds for every original walk. -/
theorem connector (pos : Positive G w) (dag : DAG G) (out : Out G T w s)
    (back : InTree G R w t) (rel : Relevant G T w s t (.vertex x)) :
    ∃ y z b c, cut G (.vertex x) y z ∧ Walk (cut T (.vertex x)) w s y b ∧
      Best G w s y b ∧ (∀ d, Walk G w z t d → Walk (cut G (.vertex x)) w z t d) ∧
      Walk (cut R (.vertex x)) w z t c ∧ Best G w z t c ∧
      Best (cut G (.vertex x)) w s t (b+w y z+c) := by
  obtain ⟨ns,nt⟩ := ends pos rel
  obtain ⟨_,_,l,r,_⟩ := obstruct pos out.1 (fun k => out.2 k) rel.2 rel.1 (vertexMark x)
  obtain ⟨_,q⟩ := rel.1
  obtain ⟨_,opt⟩ := shortest (fun _ _ e => pos e.1) q
  have us : ¬After G x s := fun h => ns (anti dag (reach l.1) h.1)
  have dt : After G x t := ⟨reach r.1,Ne.symm nt⟩
  obtain ⟨y,z,b,d,c,uy,dz,p,g,span,h,bz,win⟩ := splitPath (U:=fun y => ¬After G x y)
    (D:=After G x) (O:=fun _ => False) us dt (fun _ k => k)
    (fun _ _ _ h g => h g) out.1 back.1 (w:=w)
    (by
      intro i d u k
      apply Classical.byContradiction
      intro bad
      obtain ⟨_,_,_,a,_⟩ := obstruct pos out.1 (fun h => out.2 h) bad ⟨_,k⟩ (vertexMark x)
      apply u
      refine ⟨reach a.1,?_⟩
      cases k with
      | nil => exact Ne.symm ns
      | step _ e => exact Ne.symm e.2.2)
    (by
      intro i d h k
      obtain ⟨c,b⟩ := shortest pos (k.mono (cutSub _ _))
      exact ⟨c,b,survives dag h back.1 (back.2 b)⟩)
    opt
  rcases span with ⟨e,rfl⟩|⟨_,_,_,_,f,_⟩
  · exact ⟨_,_,_,_,e,p,g,fun _ k => survives dag dz (fun _ _ z => z) k,h,bz,win⟩
  exact False.elim f
end SubsetFT.Unlabelled
