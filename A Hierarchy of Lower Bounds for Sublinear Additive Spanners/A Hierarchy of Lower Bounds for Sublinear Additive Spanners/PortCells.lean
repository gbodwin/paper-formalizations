import Ports
set_option autoImplicit false
open Hierarchy Hierarchy.Hop Hierarchy.Hop.Weighted
open scoped Classical
noncomputable section
namespace Ports.Layout
variable {I P W : Type} {N K t : ℕ} (L : Layout I P N) (B : Box W P K)
  [Inhabited W] {x y z w : L.Vert W}

def Across (x y : L.Vert W) := ∃ i j a, L.arc i j a ∧ x=L.exit B i a ∧ y=L.enter B j a

theorem classify (h : L.Edge B x y) :
    L.idx x = L.idx y ∧ B.graph.Adjacent (L.loc x) (L.loc y) ∨ L.Across B x y := by
  cases h with
  | normal i _ e => exact Or.inl ⟨rfl,by rw [L.put_in i,L.put_in i];exact Or.inl e⟩
  | reversed i _ e => exact Or.inl ⟨rfl,by rw [L.put_in i,L.put_in i];exact Or.inr e⟩
  | seam h => exact Or.inr ⟨_,_,_,h,rfl,rfl⟩

theorem apart (h : L.Across B x y) :
    L.row (L.idx y) = L.row (L.idx x)+1 := by
  obtain ⟨i,j,a,e,rfl,rfl⟩ := h
  exact L.next _ _ _ e

theorem classify' (ht : 0<t) (h : (L.graph B ht).Adjacent x y)
    (n : L.idx x ≠ L.idx y) : L.Across B x y ∨ L.Across B y x := by
  rcases h with h|h
  · exact Or.inl ((L.classify B h).resolve_left (fun f => n f.1))
  exact Or.inr ((L.classify B h).resolve_left (fun f => n f.1.symm))

theorem fixed (h : L.Across B x y) (g : L.Across B z w)
    (f : L.idx x=L.idx z) (v : L.idx y=L.idx w) : x=z ∧ y=w := by
  obtain ⟨i,j,a,e,rfl,rfl⟩ := h
  obtain ⟨k,m,b,u,rfl,rfl⟩ := g
  change i=k at f
  change j=m at v
  subst k m
  rw [L.simple _ _ _ _ e u]
  exact ⟨rfl,rfl⟩

theorem endpoint (ht : 0<t) (h : (L.graph B ht).Adjacent x y)
    (g : (L.graph B ht).Adjacent z w) (n : L.idx x ≠ L.idx y)
    (f : L.idx x=L.idx z) (v : L.idx y=L.idx w) : x=z := by
  have m : L.idx z ≠ L.idx w := by rw [← f,← v];exact n
  rcases L.classify' B ht h n with r|r <;> rcases L.classify' B ht g m with s|s
  · exact (L.fixed B r s f v).1
  · have u := L.apart B r
    rw [f,v] at u
    have := L.apart B s
    omega
  · have u := L.apart B r
    rw [f,v] at u
    have := L.apart B s
    omega
  exact (L.fixed B r s v f).2

theorem exposed (ht : 0<t) (h : (L.graph B ht).Adjacent x y)
    (n : L.idx x ≠ L.idx y) (u : L.inner (L.idx x)) :
    ∃ b a, L.loc x = B.port b a := by
  rcases L.classify' B ht h n with ⟨i,j,a,e,rfl,rfl⟩|⟨i,j,a,e,rfl,rfl⟩
  · exact ⟨_,a,L.put_in u _⟩
  exact ⟨_,a,L.put_in u _⟩

theorem separate (ht : 0<t) (h : (L.graph B ht).Adjacent x y)
    (g : (L.graph B ht).Adjacent x z) (n : L.idx x ≠ L.idx y)
    (m : L.idx x ≠ L.idx z) (u : L.inner (L.idx x)) : L.idx y=L.idx z := by
  rcases L.classify' B ht h n with ⟨i,j,a,e,rfl,rfl⟩|⟨i,j,a,e,rfl,rfl⟩
  · rcases L.classify' B ht g m with ⟨k,r,b,t,c,rfl⟩|⟨k,r,b,t,rfl,c⟩
    · have eq : i=k := congrArg L.idx c
      subst k
      have s := congrArg L.loc c
      unfold exit at s
      change L.inner i at u
      rw [L.put_in u,L.put_in u] at s
      obtain ⟨_,rfl⟩ := B.separate _ _ _ _ s
      exact L.out _ _ _ _ e t
    have eq : i=r := congrArg L.idx c
    subst r
    have s := congrArg L.loc c
    unfold exit enter at s
    change L.inner i at u
    rw [L.put_in u,L.put_in u] at s
    have v := (B.separate _ _ _ _ s).1
    cases f : side (L.row i) <;> rw [f] at v <;> contradiction
  rcases L.classify' B ht g m with ⟨k,r,b,t,c,rfl⟩|⟨k,r,b,t,rfl,c⟩
  · have eq : j=k := congrArg L.idx c
    subst k
    have s := congrArg L.loc c
    unfold exit enter at s
    change L.inner j at u
    rw [L.put_in u,L.put_in u] at s
    have v := (B.separate _ _ _ _ s).1
    cases f : side (L.row j) <;> rw [f] at v <;> contradiction
  have eq : j=r := congrArg L.idx c
  subst r
  have s := congrArg L.loc c
  unfold enter at s
  change L.inner j at u
  rw [L.put_in u,L.put_in u] at s
  obtain ⟨_,rfl⟩ := B.separate _ _ _ _ s
  exact L.inc _ _ _ _ e t

variable [Fintype I] [Nonempty I]
def num (i : I) : ℕ := (Fintype.equivFin I i).val
omit [Nonempty I] in
theorem inj : Function.Injective (num (I:=I)) :=
  fun _ _ h => (Fintype.equivFin I).injective (Fin.ext h)
def decode (I : Type) [Fintype I] [Nonempty I] := Function.invFun (num (I:=I))
theorem undo (i : I) : decode I (num i) = i := Function.leftInverse_invFun inj i

def chooseSeam (ht : 0<t) (i j : ℕ) :=
  if h : ∃ v w : L.Vert W, (L.graph B ht).Adjacent v w ∧ L.idx v = decode I i ∧
      L.idx w = decode I j then Classical.choose h else L.put (decode I i) default

def substitution (ht : 0<t) : Substitution (L.graph B ht) B.cells where
  index x := num (L.idx x)
  loc := L.loc
  put i := L.put (decode I i)
  back x := by rw [undo,L.back]
  height i := L.row (decode I i)
  seam := L.chooseSeam B ht
  inside x y e g := by
    have h := inj g
    rcases e with e|e
    · rcases L.classify B e with p|p
      · exact p.2
      have v := L.apart B p
      rw [h] at v;omega
    rcases L.classify B e with p|p
    · exact Or.symm p.2
    have v := L.apart B p
    rw [h] at v;omega
  between x y e g := by
    rw [undo,undo]
    rcases L.classify' B ht e (mt (congrArg num) g) with h|h
    · exact Or.inl (L.apart B h).symm
    exact Or.inr (L.apart B h).symm
  glue x y e n := by
    unfold chooseSeam
    split
    next h =>
      obtain ⟨w,v,b,c⟩ := Classical.choose_spec h
      exact (L.endpoint B ht e v (mt (congrArg num) n) (b.trans (undo _)).symm (c.trans (undo _)).symm).symm
    next h => exact (h ⟨x,y,e,(undo _).symm,(undo _).symm⟩).elim
  free x y e n d g z i j := by
    have f := inj i
    by_cases a : L.inner (L.idx x)
    · obtain ⟨b,c,r⟩ := L.exposed B ht e (mt (congrArg num) n) a
      rw [r] at j
      exact Subtype.ext (Prod.ext f (r.trans (B.single b c d g _ j)))
    exact L.outside f a
  ports x y z e f n m g := by
    obtain ⟨v,a,b⟩ := g
    exact congrArg num (L.separate B ht e f (mt (congrArg num) n)
      (mt (congrArg num) m) (by by_contra h;exact b (L.outside (inj a) h)))
end Ports.Layout
end
