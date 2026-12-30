import Starts
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


variable [Inhabited V] {E : Local F J V} {H : V → ℕ} (ht : 0<t)
  (a : ∀ x, H (P.left x)=0) (b : ∀ y, H (P.right y)=h)
  (loc : ∀ i x u v, E i x u v → near (H u) (H v))
include ht a b loc in
theorem projectWalk {i j : ℕ} {x y : Site F J} {u v : V} {n : ℕ}
    (hi : i ≤ 2*l) (hj : j ≤ 2*l)
    (w : Walk (graph F J P t E) (put F J t i x u) (put F J t j y v) n) :
    layer l t h j H v+(if Projection F J (atNode F J i x) (atNode F J j y) then 0 else 2*t)
      ≤ layer l t h i H u+n := by
  let R (m : ℕ) (z : Site F J) := Projection F J (atNode F J i x) (atNode F J m z)
  let f (m : ℕ) (z : Site F J) (w : V) := layer l t h m H w+(if R m z then 0 else 2*t)
  have ext (m) (z : m=0 ∨ m=2*l) (x) (u v : V) : f m x u=f m x v := by
    simp [f,layer,show ¬(0 < m ∧ m<2*l) by omega]
  have g : Room F J P f t := by
    intro m k x y c e
    have z := bridge F J P (t:=t) H a b k e
    have prop (h : R m x) : R (m+1) y := Modular21.trans F J h (step F J P e)
    unfold f
    split_ifs <;> first | omega | contradiction | solve_by_elim
  have live (i) (z : 0 < i) (w : i<2*l) (x) (u v : V) (k : E i x u v) :
      near (f i x u) (f i x v) := by
    have m := layers (h:=h) (t:=t) z w (loc _ _ _ _ k)
    unfold near at *
    unfold f;omega
  have m := w.lower _ (fun _ _ e => gradient F J P f ext g ht live e)
  rw [(placed F J P f ext t hi _ _).2,(placed F J P f ext t hj _ _).2] at m
  have r : R i x := reflexive _ _ _
  unfold f at m
  rw [ite_eq_left r,Nat.add_zero] at m
  exact m

include ht a b loc in
theorem excursion (hl : 2≤l) (q : Query F J) {i : ℕ} {x : Site F J} {u : V} {m n : ℕ}
    (hi : i ≤ 2*l) (off : x≠site F J q i)
    (w : Walk (graph F J P t E) (start F J t q.x) (put F J t i x u) m)
    (z : Walk (graph F J P t E) (put F J t i x u) (last F J t (request F J q).2) n) :
    cost l t h+2*t ≤ m+n := by
  rw [show start F J t q.x=put F J t 0 (site F J q 0) u by simp [start,put,site0]] at w
  rw [show last F J t (request F J q).2=put F J t (2*l) (site F J q (2*l)) u by
    simp [last,put,siteEnd,request,show 2*l≠0 by omega]] at z
  have A := projectWalk F J P ht a b loc (Nat.zero_le _) hi w
  have B := projectWalk F J P ht a b loc hi le_rfl z
  rw [show layer l t h 0 H u=0 by simp [layer]] at A
  rw [show layer l t h (2*l) H u=cost l t h by simp [cost,layer]] at B
  split at A <;> split at B <;> try omega
  rename_i f g
  have e := (Modular21.unique F J (by omega) q.a.property q.b.property
      q.x.1.isLt q.x.2.isLt (u:=atNode F J i x) x.1.isLt x.2.isLt f g).2
  exact False.elim (off (Prod.ext (Fin.ext (congrArg Node.left e)) (Fin.ext (congrArg Node.right e))))
end Tower
end
