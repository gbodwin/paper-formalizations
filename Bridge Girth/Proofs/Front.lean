import FreshEdge
set_option autoImplicit false
namespace Bridge.Clean.Time.Nest.Scale.Iter
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {k b h : Nat} {q a t r c i j w : P}
  {x y z u v X Y : V} {F : Levels s E A b h}
variable {d : Nat}
variable {l : List P} {n m N B : Nat}

theorem single {X : Type} {l : List X} (nd : l.Nodup)
    (f : ∀ x ∈ l, ∀ y ∈ l, x=y) : l.length ≤ 1 := by
  cases l with
  | nil => simp
  | cons x l =>
    cases l with
    | nil => simp
    | cons y l =>
      have e := f x (by simp) y (by simp)
      exact False.elim ((List.nodup_cons.mp nd).1 (by simp [e]))

theorem rankDifferent (L : Law E A s k) (hk : 4 ≤ k) (lim : 2*m+3 ≤ k)
    (p : Reach F q a m t) (w : Reach F q a m r) (qa : A q a) (tr : A t r) :
    F.rank q t ≠ F.rank q r := by
  have qt := p.later L.ord qa
  cases w with
  | zero => cases p; exact False.elim (L.ord.irr _ tr)
  | push pre last =>
    obtain ⟨u,v,B,l,d⟩ := last.1.2.2.2.2.1
    have pen' := funnel L hk pre last B p tr (by omega)
    apply F.separate _ _ _ _ _ _ qt tr last.1.2.2.2.1 B l d pen'
    cases p with
    | push _ e => exact ⟨_,e.1.2.2.2.1⟩

theorem width (L : Law E A s k) (hk : 4 ≤ k) (lim : 2*m+3 ≤ k)
    (pos : 0<m) (qa : A q a) (nd : ps.Nodup)
    (all : ∀ t ∈ ps, Reach F q a m t) : ps.length ≤ h := by
  apply Nat.le_trans _ (Nat.le_of_eq (List.length_range (n := h)))
  apply cardMap (f := F.rank q) nd
  · intro t mt
    have p := all t mt
    have qt := p.later L.ord qa
    cases p with
    | zero => omega
    | push _ e => exact List.mem_range.mpr (F.low _ _ _ qt e.1.2.2.2.1)
  intro t mt r mr eq
  apply Classical.byContradiction; intro ne
  rcases L.ord.total _ _ ne with d|d
  · exact rankDifferent L hk lim (all _ mt) (all _ mr) qa d eq
  exact rankDifferent L hk lim (all _ mr) (all _ mt) qa d eq.symm

def nextAt (F : Levels s E A b h) (ps : List P) (q : P)
    (W : P → Prop) (t : P) (x : V) := ∃ r ∈ ps, exitAt F x q t r ∧ W r

def Deep (F : Levels s E A b h) (ps : List P) (vs : List V) (B : Nat) (q : P) :
    Nat → P → Prop
  | 0, _ => True
  | i+1, t => B < count vs (nextAt F ps q (Deep F ps vs B q i) t)

def front (F : Levels s E A b h) (ps : List P) (vs : List V) (B : Nat) (q a : P)
    (m n : Nat) (t : P) := Reach F q a m t ∧ Deep F ps vs B q n t

def child (F : Levels s E A b h) (ps : List P) (vs : List V) (B : Nat) (q a : P)
    (m n : Nat) (t r : P) := Deep F ps vs B q n r ∧ ∃ x, fresh F q a m t x ∧ exitAt F x q t r

theorem byChoice {X Z : Type} {l : List X} {s : List Z} (R : X → Z → Prop)
    (nd : l.Nodup) (ex : ∀ x ∈ l, ∃ z ∈ s, R x z)
    (unique : ∀ x y z, R x z → R y z → x=y) : l.length ≤ s.length := by
  cases s with
  | nil =>
    cases l with
    | nil => simp
    | cons x l => obtain ⟨_,z,_⟩ := ex x (by simp); contradiction
  | cons a s =>
    classical
    let f := fun x => if h : x ∈ l then Classical.choose (ex x h) else a
    have ok : ∀ x ∈ l, f x ∈ (a::s) ∧ R x (f x) := by
      intro x m
      simpa [f,m] using Classical.choose_spec (ex x m)
    apply cardMap (f := f) nd _ (fun _ m => (ok _ m).1)
    intro x m y n e
    exact unique _ _ _ (ok _ m).2 (by rw [e]; exact (ok _ n).2)

end Bridge.Clean.Time.Nest.Scale.Iter
