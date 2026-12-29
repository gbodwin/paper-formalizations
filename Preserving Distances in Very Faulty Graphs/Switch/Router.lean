import Switch.Two
namespace VeryFaulty.Unit.Switch
open Tracks
variable {C R U I J S P : Type} {g : ℕ}

structure Geometry (R I J S P : Type) (g : ℕ) where
  T : System S P (I × J) g
  a : R → I → S
  b : R → J → P
  inj : ∀ i, Function.Injective (fun r => a r i)
  finish : ∀ r i j, T.pos (a r i) (i,j) (Fin.last g) = b r j

abbrev Datum (C R I J : Type) := C × R × I × J
abbrev Entry (C R I : Type) := C × R × I
abbrev Demand (C R I J : Type) := Sq (Datum C R I J)
abbrev Vert (C S P I J : Type) (g : ℕ) := Sq C × AB.N S P (I × J) (Fin 1) g
abbrev Total (C R U I J S P : Type) (g : ℕ) :=
  Gate.Outer (Entry C R I) (Entry C R J) (U × I) (U × J) (C × S) (C × P) (Vert C S P I J g) g
variable (M : Matching C R U) (F : Geometry R I J S P g)
def L : Gate (Entry C R I) (U × I) (C × S) :=
  ⟨fun e => (M.left e.1 e.2.1,e.2.2),fun e => (e.1,F.a e.2.1 e.2.2)⟩
def H : Gate (Entry C R J) (U × J) (C × P) :=
  ⟨fun e => (M.right e.1 e.2.1,e.2.2),fun e => (e.1,F.b e.2.1 e.2.2)⟩
def li (d : Datum C R I J) : Entry C R I := (d.1,d.2.1,d.2.2.1)
def ri (d : Datum C R I J) : Entry C R J := (d.1,d.2.1,d.2.2.2)
def copy (d : Demand C R I J) := (d.1.1,d.2.1)
def route (d : Demand C R I J) : RouteId S (I × J) (Fin 1) :=
  (0,F.a d.1.2.1 d.1.2.2.1,F.a d.2.2.1 d.2.2.2.1,d.1.2.2,d.2.2.2)
def X (s : Sq (C × S)) : Vert C S P I J g :=
  ((s.1.1,s.2.1),AB.left F.T 0 (s.1.2,s.2.2))
def Y (t : Sq (C × P)) : Vert C S P I J g :=
  ((t.1.1,t.2.1),AB.right (0,t.1.2,t.2.2))
def src (d : Demand C R I J) := twice (L M F).mark (twice li d)
def dst (d : Demand C R I J) := twice (H M F).mark (twice ri d)

theorem unique : Function.Injective (fun d : Demand C R I J => (copy d,route F d)) := by
  rintro ⟨⟨c,r,i⟩,d,s,j⟩ ⟨⟨u,v,k⟩,w,t,l⟩ h
  simp only [copy,route,Prod.mk.injEq] at h
  obtain ⟨⟨rfl,rfl⟩,_,a,b,rfl,rfl⟩ := h
  rw [F.inj _ a,F.inj _ b]

theorem force (d : Datum C R I J) (u : Entry C R I) (v : Entry C R J)
    (a : (L M F).mark u = (L M F).mark (li d))
    (b : (H M F).mark v = (H M F).mark (ri d))
    (k : u.1 = v.1) : u = li d ∧ v = ri d := by
  rcases d with ⟨c,r,i,j⟩
  rcases u with ⟨e,p,z⟩
  rcases v with ⟨f,q,w⟩
  change e = f at k
  subst f
  simp only [L,H,li,ri,Prod.mk.injEq] at a b
  obtain ⟨rfl,rfl,rfl⟩ := M.induced c r e p q a.1.symm b.1.symm
  rw [a.2,b.2]
  exact ⟨rfl,rfl⟩

theorem endY (d : Demand C R I J) :
    Y (I := I) (J := J) (S := S) (g := g) (twice (H M F).key (twice ri d)) =
    (copy d,AB.right (y F.T (route F d))) := by
  simp only [Y,twice,H,ri,copy,y,route,F.finish]

variable [Fintype S] [Fintype P] [Fintype I] [Fintype J] [Fintype C] [Fintype R] [Fintype U]
set_option synthInstance.maxSize 8192
noncomputable abbrev pool := many (AB.core F.T (0 : Fin 1) (fun _ => true))
  (AB.owned F.T 0) (copy (C := C)) (route F)
noncomputable abbrev graph (z : Demand C R I J → Bool) :=
  Gate.net (L M F) (H M F) (X F) Y (pool F z) g

theorem fixed : Fixed (graph M F) :=
  Gate.fixed _ _ _ _ (many_fixed _ (fun _ _ ne => AB.disjoint F.T 0 ne) (unique F))

omit [Fintype U] [Fintype R] in
theorem lower (hg : 0 < g) (z : Demand C R I J → Bool) :
    Separated (pool F z) (X F) Y (AB.dist g) := by
  classical
  intro i j n p
  exact (AB.repaired F.T 0 hg).sep _ _ _ n (many_pull p).2

theorem code (hg : 0 < g) :
    Code (graph M F) Shell.left Shell.right (src M F) (dst M F)
      (Gate.span (AB.dist g) g) g := by
  classical
  have A := AB.repaired F.T (0 : Fin 1) hg
  refine ⟨fun _ => Gate.clean _ _ _ _ (many_clean A.clean),
    fun z => Gate.sep _ _ _ _ (lower F hg z),?_,?_⟩
  · intro z d b
    apply Gate.short _ _ _ _ hg (twice li d) (twice ri d)
    rw [endY]
    apply many_short
    apply A.yes _ (route F d)
    simp only [mask,decide_eq_true_eq]
    intro e a h
    exact (show e = d from unique F (Prod.ext a h)).symm ▸ b
  · intro z d b
    apply Gate.bound _ _ _ _ (lower F hg z)
    intro i j a h n p
    have k := (many_pull p).1
    obtain ⟨e,f⟩ := force M F d.1 i.1 j.1 (Prod.mk.inj a).1 (Prod.mk.inj h).1 (Prod.mk.inj k).1
    obtain ⟨u,v⟩ := force M F d.2 i.2 j.2 (Prod.mk.inj a).2 (Prod.mk.inj h).2 (Prod.mk.inj k).2
    have ei : i = twice li d := Prod.ext e u
    have ej : j = twice ri d := Prod.ext f v
    rw [ei,ej,endY] at p
    apply A.no _ (route F d) _ n (many_pull p).2
    simp only [mask,decide_eq_false_iff_not]; exact fun t => by have := t d rfl rfl; simp [b] at this
end VeryFaulty.Unit.Switch
