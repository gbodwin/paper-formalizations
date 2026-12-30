import Prune
import Thinning
set_option autoImplicit false
namespace Bridge.Clean
variable {P V : Type} {E : Edge P V}
abbrev Rows (P V : Type) := List (P × V)
def inc (s : Rows P V) (p : P) (x : V) := (p,x) ∈ s

def along (E : Edge P V) (x y : P × V) :=
  x.1 = y.1 ∧ E x.1 x.2 y.2

def across (rank : P → Nat) (x y : P × V) :=
  x.2 = y.2 ∧ rank x.1 < rank y.1

variable {s t : Rows P V} {ps : List P} {vs : List V}
theorem rowSide (h : System E (inc s)) : Side s Prod.fst (along E) := by
  refine ⟨fun a => a.1,fun a => h.irr a.2,?_,?_⟩
  · intro x y z a b
    have yz := b.2
    rw [← a.1] at yz
    exact ⟨a.1.trans b.1,h.trans a.2 yz⟩
  · rintro ⟨p,x⟩ hx ⟨q,y⟩ hy eq ne
    change p = q at eq
    subst q
    rcases h.total (p := p) (x := x) (y := y) hx hy
        (fun e => ne (Prod.ext rfl e)) with a|a
    · exact .inl ⟨rfl,a⟩
    · exact .inr ⟨rfl,a⟩

theorem colSide (rank : P → Nat) (inj : ∀ p ∈ ps, ∀ q ∈ ps, rank p = rank q → p = q)
    (labels : ∀ x ∈ s, x.1 ∈ ps) : Side s Prod.snd (across rank) := by
  refine ⟨fun a => a.1,fun a => Nat.lt_irrefl _ a.2,
    fun a b => ⟨a.1.trans b.1,Nat.lt_trans a.2 b.2⟩,?_⟩
  intro x hx y hy eq ne
  have diff : rank x.1 ≠ rank y.1 :=
    fun e => ne (Prod.ext (inj _ (labels x hx) _ (labels y hy) e) eq)
  exact (Nat.lt_or_gt_of_ne diff).imp (fun a => ⟨eq,a⟩) (fun a => ⟨eq.symm,a⟩)

theorem ranking (ps : List P) :
    ∃ rank : P → Nat, ∀ p ∈ ps, ∀ q ∈ ps, rank p = rank q → p = q := by
  classical
  refine ⟨fun p => ps.idxOf p,?_⟩
  intro p hp q hq eq
  have a := List.idxOf_lt_length_iff.mpr hp
  have b := List.idxOf_lt_length_iff.mpr hq
  have t : ps[ps.idxOf p]? = some p := by rw [List.getElem?_eq_getElem a,List.getElem_idxOf]
  change ps.idxOf p = ps.idxOf q at eq
  rw [eq,List.getElem?_eq_getElem b,List.getElem_idxOf] at t
  exact (Option.some.inj t).symm

abbrev Expanded (P V : Type) := Rows (P × Nat) (V × Nat)
def induced (E : Edge P V) (u : Expanded P V) : Edge (P × Nat) (V × Nat) :=
  fun p x y => inc u p x ∧ inc u p y ∧ E p.1 x.1 y.1
def pair (f : P × V → P × Nat) (g : P × V → V × Nat) (x : P × V) :=
  (f x,g x)

variable {f : P × V → P × Nat} {g : P × V → V × Nat}
structure Lifted (f : P × V → P × Nat) (g : P × V → V × Nat) : Prop where
  row : ∀ x, (f x).1 = x.1
  col : ∀ x, (g x).1 = x.2

theorem Lifted.inject (h : Lifted f g) (x y : P × V)
    (eq : pair f g x = pair f g y) : x = y := by
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  exact Prod.ext ((h.row x).symm.trans ((congrArg Prod.fst a).trans (h.row y)))
    ((h.col x).symm.trans ((congrArg Prod.fst b).trans (h.col y)))

theorem Lifted.decode (h : Lifted f g) {p : P × Nat} {x : V × Nat}
    (a : inc (t.map (pair f g)) p x) :
    (p.1,x.1) ∈ t ∧ f (p.1,x.1) = p ∧ g (p.1,x.1) = x := by
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp a
  obtain ⟨e,d⟩ := Prod.mk.inj eq
  have idz : (p.1,x.1) = z := Prod.ext
    ((congrArg Prod.fst e.symm).trans (h.row z))
    ((congrArg Prod.fst d.symm).trans (h.col z))
  rw [idz]
  exact ⟨hz,e,d⟩

theorem Lifted.system (h : Lifted f g) (sys : System E (inc s)) (ts : t.Sublist s) :
    System (induced E (t.map (pair f g))) (inc (t.map (pair f g))) := by
  refine ⟨fun a => sys.irr a.2.2,fun a b => ⟨a.1,b.2.1,sys.trans a.2.2 b.2.2⟩,
    fun a => ⟨a.1,a.2.1⟩,?_⟩
  intro p x y a b ne
  obtain ⟨xt,_,gx⟩ := h.decode a
  obtain ⟨yt,_,gy⟩ := h.decode b
  have neq : x.1 ≠ y.1 := by
    intro eq
    rw [eq] at gx
    exact ne (gx.symm.trans gy)
  exact (sys.total (p := p.1) (x := x.1) (y := y.1) (ts.subset xt) (ts.subset yt) neq).imp
    (fun xy => ⟨a,b,xy⟩) (fun yx => ⟨b,a,yx⟩)

def Respect (A : P → P → Prop) (B : P × Nat → P × Nat → Prop) :=
  ∀ ⦃p q⦄, B p q → p.1 ≠ q.1 → A p.1 q.1

theorem liftRef {A : P → P → Prop} {B : P × Nat → P × Nat → Prop}
    (sys : System E (inc s)) (ts : t.Sublist s) (C : Nat)
    (hc : ∀ x, (g x).1 = x.2) (ord : Respect A B) :
    Refinement E A (induced E (t.map (pair (tag s Prod.fst (along E) C) g))) B
      Prod.fst Prod.fst := by
  let F := tag s Prod.fst (along E) C
  have h : Lifted F g := ⟨fun _ => rfl,hc⟩
  refine ⟨fun _ _ _ a => a.2.2,ord,?_⟩
  intro p q x y z w ne eq xy zw
  obtain ⟨xt,fx,_⟩ := h.decode xy.1
  obtain ⟨yt,fy,_⟩ := h.decode xy.2.1
  obtain ⟨zt,fz,_⟩ := h.decode zw.1
  obtain ⟨wt,fw,_⟩ := h.decode zw.2.1
  have diff : p.2 ≠ q.2 := fun d => ne (Prod.ext eq d)
  rcases Nat.lt_or_gt_of_ne diff with lt|lt
  · left
    have r := (rowSide sys).blockOrder (C := C) (ts.subset yt) (ts.subset zt) eq
      (by change (F _).2 < (F _).2; rw [fy,fz]; exact lt)
    rw [← eq]
    exact r.2
  · right
    exact ((rowSide sys).blockOrder (C := C) (ts.subset wt) (ts.subset xt) eq.symm
      (by change (F _).2 < (F _).2; rw [fw,fx]; exact lt)).2

end Bridge.Clean
