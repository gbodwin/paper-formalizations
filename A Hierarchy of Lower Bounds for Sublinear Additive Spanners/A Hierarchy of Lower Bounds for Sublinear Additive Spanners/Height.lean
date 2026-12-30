import Switch
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)

variable {left : X → V} {right : Y → V} {A : Finset (X × Y)}
structure Floor (B : Basis V left right A d r) (h : ℕ) where
  H : V → ℕ
  lo : ∀ x, H (left x)=0
  hi : ∀ y, H (right y)=h
  lip : ∀ f u v, B.mask f u v → near (H u) (H v)

theorem height {E : V → V → Prop} (sym : ∀ x y, E x y → E y x) {x y : V}
    (long : ∀ n, Walk E x y n → D ≤ n) {H : V → ℕ} (lo : H x=0) (hi : H y=h)
    (hd : h≤D) (lip : ∀ u v, E u v → near (H u) (H v)) :
    ∃ R : V → ℕ, R x=0 ∧ R y=D ∧ (∀ u, H u≤R u ∧ R u≤H u+(D-h)) ∧
      ∀ u v, E u v → near (R u) (R v) := by
  have p (u : V) : ∃ n, n=D ∨ Walk E x u n := ⟨_,Or.inl rfl⟩
  let g (u : V) := Nat.find (p u)
  have a (u : V) : g u ≤ D := Nat.find_min' (p u) (Or.inl rfl)
  have b (u v : V) (e : E u v) : g v ≤ g u + 1 := by
    rcases Nat.find_spec (p u) with eq|w
    · change g u=D at eq
      exact (a v).trans (by omega)
    exact Nat.find_min' (p v) (Or.inr (.join w (.step e)))
  have c : g x≤0 := Nat.find_min' (p x) (Or.inr (.nil x))
  have m : D≤g y := (Nat.find_spec (p y)).elim (fun z => z.ge) (long _)
  refine ⟨fun u => max (H u) (min (H u+(D-h)) (g u)),by dsimp;omega,
    by dsimp;omega,fun u => by dsimp;omega,?_⟩
  intro u v e
  have k := b u v e
  have k' := b v u (sym _ _ e)
  have j := lip u v e
  unfold near at *
  dsimp
  omega

def cost (l t d : ℕ) := 2*l*t+(2*l-1)*d

variable [Inhabited V] (q : Query F J)
def start (t : ℕ) (x : Site F J) : Expanded F J t V := .inl (false,x)
def last (t : ℕ) (x : Site F J) : Expanded F J t V := .inl (true,x)
def request := (q.x,finish F J q.x q.a q.b l)

theorem longer (hl : 2≤l) (ht : 0<t) {H R : V → ℕ}
    (a : ∀ x, H (P.left x)=0) (b : ∀ y, H (P.right y)=h)
    (s : R (P.left q.a)=0) (w : R (P.right q.b)=D)
    (le : h≤D) (slack : (2*l-1)*(D-h)≤2*t)
    (bra : ∀ u, H u ≤ R u ∧ R u ≤ H u+(D-h)) {E : Local F J V}
    (base : ∀ i x u v, E i x u v → near (H u) (H v))
    (high : ∀ i u v, E i (site F J q i) u v → near (R u) (R v))
    {n} (path : Walk (graph F J P t E) (start F J t q.x) (last F J t (request F J q).2) n) :
    cost l t D ≤ n := by
  have localH : ∀ i, 0 < i → i<2*l → ∀ x u v, E i x u v →
      near (value F J q t h D H R i x u) (value F J q t h D H R i x v) := by
    intro i pos m x u v e
    unfold value
    split
    · subst x
      exact layers pos m (high _ _ _ e)
    have z := layers (h:=h) (t:=t) pos m (base _ _ _ _ e)
    unfold near at *
    omega
  have z := path.lower _ (fun _ _ e => gradient F J P _ (exterior F J q H R)
    (room F J P q hl a b s w le slack bra) ht localH e)
  change value F J q t h D H R (2*l) (request F J q).2 default ≤
    value F J q t h D H R 0 q.x default + n at z
  simpa [cost,value,request,site0,siteEnd,layer] using z
end Tower
end
