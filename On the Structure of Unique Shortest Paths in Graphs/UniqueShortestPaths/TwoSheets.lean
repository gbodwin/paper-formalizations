import UniqueShortestPaths.Unordered

/-! Printed p. 8. Duplicate the two readings of each polygon. Track side positions
even for loops, repeated edges and repeated paths. Choose a connected component
only after proving that its projection contains every base face. -/
noncomputable section
namespace UniqueShortestPaths.TwoSheets
open Set
open scoped Classical
universe u v
variable {I : Type u} {V : Type v} {P Q : I → Path V}

def Linked (m : Side P ≃ Side Q) := ∀ A : Set I,
  (∀ s, s.1 ∈ A ↔ (m s).1 ∈ A) → A.Nonempty → ∀ i, i ∈ A

def read (p : Path V) (b : Bool) := if b then p.reverse else p
def dir (x : V × V) (b : Bool) := if b then x.swap else x

theorem align {x y : V × V} (h : Unordered x y) :
    ∃ e : Equiv.Perm Bool, ∀ b, dir x b = dir y (e b) := by
  rcases h with rfl|rfl
  · exact ⟨Equiv.refl _, fun _ => rfl⟩
  exact ⟨⟨not,not,Bool.not_not,Bool.not_not⟩,by intro b; cases b <;> rfl⟩

theorem snoc (p : Path V) (a : V) :
    (p.snoc a).sides = p.sides ++ [(p.target,a)] := by
  induction p with
  | last => rfl
  | step b q ih => simp [Path.snoc, Path.sides, Path.target, ih]

theorem backwards (p : Path V) :
    p.reverse.sides = p.sides.reverse.map Prod.swap := by
  induction p with
  | last => rfl
  | step a q ih => simp [Path.reverse,snoc,ih,Path.sides]

def slots (p : Path V) (b : Bool) :
    Fin p.sides.length ≃ Fin (read p b).sides.length :=
  match b with
  | false => Equiv.refl _
  | true => (show Equiv.Perm (Fin p.sides.length) from
      ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩).trans
      (finCongr (by simp [read,backwards]))

theorem at_slot (p : Path V) (b : Bool) (k : Fin p.sides.length) :
    (read p b).sides.get (slots p b k) = dir (p.sides.get k) b := by
  cases b with
  | false => rfl
  | true =>
    change (read p true).sides.get _ = (p.sides.get k).swap
    simp only [List.get_eq_getElem]
    have hb : (read p true).sides = p.sides.reverse.map Prod.swap := backwards p
    rw [getElem_congr_coll hb,List.getElem_map,List.getElem_reverse]
    have h : p.sides.length - 1 - (slots p true k).val = k.val := by
      change p.sides.length - 1 - k.rev.val = k.val
      simp only [Fin.rev]; omega
    rw [getElem_congr_idx h]

def lift (P : I → Path V) (a : I → Equiv.Perm Bool) (i : Bool × I) :=
  read (P i.2) (a i.2 i.1)

def copy (P : I → Path V) (a : I → Equiv.Perm Bool) :
    Bool × Side P ≃ Side (lift P a) where
  toFun x := ⟨(x.1,x.2.1),slots (P x.2.1) (a x.2.1 x.1) x.2.2⟩
  invFun s := (s.1.1,⟨s.1.2,(slots (P s.1.2) (a s.1.2 s.1.1)).symm s.2⟩)
  left_inv := by rintro ⟨b,i,k⟩; simp
  right_inv := by rintro ⟨⟨b,i⟩,k⟩; exact congrArg (Sigma.mk (β := fun x => Fin (lift P a x).sides.length) (b,i)) ((slots (P i) (a i b)).apply_symm_apply k)

theorem copied (P : I → Path V) (a : I → Equiv.Perm Bool) (b : Bool) (s : Side P) :
    label (lift P a) (copy P a (b,s)) = dir (label P s) (a s.1 b) :=
  at_slot _ _ _

def across (m : Side P ≃ Side Q) (t : Side P → Equiv.Perm Bool) :
    Bool × Side P ≃ Bool × Side Q where
  toFun x := (t x.2 x.1,m x.2)
  invFun y := ((t (m.symm y.2)).symm y.1,m.symm y.2)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

theorem doubled (m : UPairing P Q) :
    ∃ (a c : I → Equiv.Perm Bool) (t : Side P → Equiv.Perm Bool)
      (b : Pairing (lift P a) (lift Q c)),
      ∀ s j, b.matchSide (copy P a (j,s)) = copy Q c (t s j,m.matchSide s) := by
  choose c hc using fun i => align (m.ends i)
  choose r hr using fun s => align (m.same s)
  let a := fun _ : I => Equiv.refl Bool
  let t := fun s => (r s).trans (c (m.matchSide s).1).symm
  let f := (copy P a).symm.trans ((across m.matchSide t).trans (copy Q c))
  have h (s : Side P) (j : Bool) :
      f (copy P a (j,s)) = copy Q c (t s j,m.matchSide s) := by
    simp only [f,Equiv.trans_apply,Equiv.symm_apply_apply]; rfl
  have ends (p : Path V) (j : Bool) :
      ((read p j).source,(read p j).target) = dir (p.source,p.target) j := by
    cases j <;> simp [read,dir]
  have e (i : Bool × I) :
      ((lift P a i).source,(lift P a i).target) =
      ((lift Q c i).source,(lift Q c i).target) := by
    unfold lift; rw [ends,ends]; exact hc _ _
  refine ⟨a,c,t,⟨fun i => (Prod.mk.inj (e i)).1,fun i => (Prod.mk.inj (e i)).2,f,?_⟩,h⟩
  intro x
  obtain ⟨⟨j,s⟩,rfl⟩ := (copy P a).surjective x
  rw [h,copied,copied]
  simp only [t,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact hr _ _

theorem full {A : Set (Bool × I)} (all : ∀ i, ∃ j, (j,i) ∈ A)
    (P : I → Path V) (a : I → Equiv.Perm Bool) :
    saturate (range fun i : A => lift P a i.val) = saturate (range P) := by
  have aux (i : Bool × I) : lift P a i ∈ saturate (range P) := by
    unfold lift read
    split
    · exact (saturate_reverse _ _).mpr (.inl ⟨_,rfl⟩)
    exact .inl ⟨_,rfl⟩
  have back (i : I) : P i ∈ saturate (range fun x : A => lift P a x.val) := by
    obtain ⟨j,hj⟩ := all i
    by_cases h : a i j = true
    · exact .inr ⟨⟨(j,i),hj⟩,by simp [lift,read,h]⟩
    exact .inl ⟨⟨(j,i),hj⟩,by simp [lift,read,h]⟩
  ext p
  constructor
  · rintro (⟨i,rfl⟩|⟨i,hi⟩)
    · exact aux _
    exact (saturate_reverse _ _).mp (hi ▸ aux i.val)
  rintro (⟨i,rfl⟩|⟨i,hi⟩)
  · exact back _
  exact (saturate_reverse _ _).mp (hi ▸ back i)

theorem sew [Finite I] [Nonempty I] (m : UPairing P Q) (conn : Linked m.matchSide) :
    ∃ g : Gluing.{u,v} V, saturate (imagePaths g.colorful g.pairing.project) =
      saturate (range P) ∧ saturate (imagePaths g.gray g.pairing.project) =
      saturate (range Q) := by
  obtain ⟨a,c,t,b,h⟩ := doubled m
  obtain ⟨A,ha,hne,hconn⟩ := b.component
  have all : ∀ i, ∃ j, (j,i) ∈ A := by
    apply conn {i | ∃ j, (j,i) ∈ A}
    · intro s
      have eq (j) : (j,s.1) ∈ A ↔ (t s j,(m.matchSide s).1) ∈ A := by
        have he := ha (copy P a (j,s))
        rw [h] at he
        exact he
      constructor
      · rintro ⟨j,hj⟩
        exact ⟨_,(eq j).mp hj⟩
      rintro ⟨j,hj⟩
      obtain ⟨k,rfl⟩ := (t s).surjective j
      exact ⟨_,(eq k).mpr hj⟩
    obtain ⟨⟨j,i⟩,hi⟩ := hne
    exact ⟨i,j,hi⟩
  let g : Gluing.{u,v} V := ⟨A,Fintype.ofFinite _,hne.to_subtype,
    fun i => lift P a i.val,fun i => lift Q c i.val,b.restrict A ha,hconn⟩
  refine ⟨g,?_⟩
  rw [g.images.1,g.images.2]
  exact ⟨full all P a, full all Q c⟩

end UniqueShortestPaths.TwoSheets
end
