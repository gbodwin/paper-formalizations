import PortCells
import Periodic61
set_option autoImplicit false
open Hierarchy Hierarchy.Hop Hierarchy.Hop.Weighted Modular21
open scoped Classical
noncomputable section
namespace Ports
variable {l : ℕ} (F : Alphabet l)
abbrev Letter := Periodic61.Label F
abbrev X := Fin F.modulus
abbrev Start := X F × X F
abbrev Site := Fin (2*l+1) × Start F
abbrev First := Fin (l+1) × X F
abbrev Request := X F × Letter F

def add (x : X F) (a : Letter F) : X F :=
  ⟨(x.val+a.val.val)%F.modulus,Nat.mod_lt _ (by have := x.isLt;omega)⟩

theorem label {x : X F} {a b : Letter F}
    (e : add F x a = add F x b) : a=b := by
  have s : x.val+a.val.val ≡ x.val+b.val.val [MOD F.modulus] := congrArg Fin.val e
  apply Subtype.ext
  apply Fin.ext
  apply Alphabet.noWrap ((Nat.ModEq.refl x.val).add_left_cancel s)
    (F.positive _ a.property) (F.positive _ b.property)
  · exact Nat.le_of_lt_succ a.val.isLt
  exact Nat.le_of_lt_succ b.val.isLt

theorem source {x y : X F} {a : Letter F} (e : add F x a = add F y a) : x=y := by
  have s : x.val+a.val.val ≡ y.val+a.val.val [MOD F.modulus] := congrArg Fin.val e
  exact Fin.ext (((Nat.ModEq.refl _).add_right_cancel s).eq_of_lt_of_lt x.isLt y.isLt)

def bump (b : Bool) (s : Start F) (a : Letter F) : Start F :=
  if b then (s.1,add F s.2 a) else (add F s.1 a,s.2)

variable {P : Type} (π : Letter F ≃ P)

def layout : Layout (Site F) P (2*l) where
  row x := x.1.val
  bound x := Nat.le_of_lt_succ x.1.isLt
  arc x y a := y.1.val=x.1.val+1 ∧ y.2=bump F (side x.1.val) x.2 (π.symm a)
  next _ _ _ e := e.1
  simple x y a b u v := by
    apply π.symm.injective
    have e := u.2.symm.trans v.2
    unfold bump at e
    split at e
    · exact label F (Prod.mk.inj e).2
    exact label F (Prod.mk.inj e).1
  out _ _ _ _ u v := Prod.ext (Fin.ext (u.1.trans v.1.symm)) (u.2.trans v.2.symm)
  inc i j k a u v := by
    have t : j.1.val=k.1.val := Nat.add_right_cancel (u.1.symm.trans v.1)
    refine Prod.ext (Fin.ext t) ?_
    have e := u.2.symm.trans v.2
    rw [t] at e
    unfold bump at e
    split at e
    · exact Prod.ext (Prod.mk.inj e).1 (source F (Prod.mk.inj e).2)
    exact Prod.ext (source F (Prod.mk.inj e).1) (Prod.mk.inj e).2

def base : Weighted (First F) where
  edge x y := y.1.val=x.1.val+1 ∧ ∃ a, y.2=add F x.2 a
  level x := x.1.val
  up _ _ e := e.1.ge

open Layout
variable [NeZero F.modulus]

def bottom : (base F).Cells 1 where
  tag d x := if d=0 then num x else 0
  above _ _ := 0
  layer _ i := (decode (First F) i).1.val
  attach _ i _ := decode (First F) i
  atom := inj
  root _ _ := rfl
  parent d x := by simp
  layered d x y e h _ := by
    have z : d=0 := by by_contra g;exact h (by simp [g])
    simp only [z,ite_true,undo]
    rcases e with e|e
    · exact Or.inl e.1.symm
    exact Or.inr e.1.symm
  endpoint d x y _ h _ := by
    have z : d=0 := by by_contra g;exact h (by simp [g])
    simp [z,undo]
  portAtom d _ _ _ h := (h (by simp)).elim
  distinct d x y z _ _ n _ _ _ g := by
    have h : d=0 := by by_contra h;exact n (by simp [h])
    obtain ⟨v,u,w⟩ := g
    simp only [h,ite_true] at u
    exact (w (inj u)).elim

def endRow (n : ℕ) (b : Bool) : Fin (n+1) := ⟨if b then n else 0,by split <;> omega⟩
theorem endsDistinct {n : ℕ} (hn : 0<n) {b c : Bool} (e : endRow n b=endRow n c) : b=c := by
  have g := congrArg Fin.val e
  cases b <;> cases c <;> simp [endRow] at * <;> omega

def firstBox (hl : 2 ≤ l) : Box (First F) (X F) 1 where
  graph := base F
  cells := bottom F
  D := l
  bound w := Nat.le_of_lt_succ w.1.isLt
  port b a := (endRow l b,a)
  ends _ _ := rfl
  separate _ _ _ _ e := ⟨endsDistinct (by omega) (Prod.mk.inj e).1,(Prod.mk.inj e).2⟩
  single _ _ d h z e := by
    have hd : d=0 := by omega
    subst d
    exact (bottom F).atom e
end Ports
end
