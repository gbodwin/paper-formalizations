import OriginFork
set_option autoImplicit false
namespace Bridge.Clean.Origin.Fork
variable {t i j q r x y k : Nat}

def shape (t q x : Nat) :=
  (q=0 ∧ x≤4+t) ∨
  (q=1 ∧ (x=1 ∨ x=2 ∨ (5+t≤x ∧ x≤7+2*t))) ∨
  (q=2 ∧ (x=0 ∨ x=3 ∨ 8+2*t≤x))

theorem classify (a : inc (rows t) q x) : shape t q x := by
  obtain ⟨u,i,b,rfl⟩ := incidence.mp a
  unfold point shape len at *
  grind

theorem overlap (a : inc (rows t) q x) (b : inc (rows t) r x) (ne : q≠r) :
    x<4 ∧ ((q=0 ∧ r≠0) ∨ (q≠0 ∧ r=0)) := by
  have c := classify a
  have d := classify b
  unfold shape at *
  omega

def bare (q x y : Nat) :=
  (q=0 ∧ ((x=2 ∧ y=3) ∨ (x=0 ∧ y=1) ∨ ((x=2 ∨ x=3) ∧ y<2))) ∨
  (q=1 ∧ x=1 ∧ y=2) ∨ (q=2 ∧ x=0 ∧ y=3)

theorem shared (e : edge t q x y) (a : x<4) (b : y<4) : bare q x y := by
  obtain ⟨p,i,j,h,c,rfl,rfl⟩ := e
  unfold len at c
  unfold point at a b ⊢
  unfold bare
  rcases (show q=0 ∨ q=1 ∨ q=2 by omega) with rfl|rfl|rfl <;> grind

theorem ordinary (t k : Nat) : Free (edge t) All k := by
  intro r m v e _ w
  have d := (data t).sys
  have p := w.pos
  have u : edge t (e 0) (v 0) (v 1) := w.step 0 p
  have a := w.diff 0 p
  have f := w.step (m-1) (by omega)
  rw [show m-1+1=m by omega] at f
  have b := w.diff (m-1) (by omega)
  have c := overlap (d.support u).1 (d.support w.river).1 a
  have g := overlap (d.support f).2 (d.support w.river).2 b
  by_cases one : m=1
  · subst m
    have r₀ := shared w.river c.1 g.1
    have r₁ := shared u c.1 g.1
    unfold bare at *
    omega
  have l := w.paths 0 1 (by omega) (by omega)
  have n := overlap (d.support u).2 (d.support (w.step 1 (by omega))).1 l
  have r₀ := w.diff 1 (by omega)
  have t₀ := w.paths 0 (m-1) (by omega) (by omega)
  omega

def src (t : Nat) := [4,5+t,8+2*t]

theorem firstPoint (_p : q < 3) : point t q 0 ∈ src t := by
  simp [src,point];grind

theorem later (_p : q < 3) (m : i<len t) (a : point t q i∈src t) : i=0 := by
  simp [point,src] at a
  unfold len at m
  grind

theorem first (t : Nat) : First (edge t) (rows t) (src t) := by
  rintro ⟨q,x⟩ u
  obtain ⟨p,i,m,rfl⟩ := incidence.mp u
  refine ⟨(q,point t q 0),incidence.mpr ⟨p,0,by omega,rfl⟩,firstPoint p,⟨rfl,?_⟩,?_⟩
  · by_cases e : i=0
    · subst i;exact .inl rfl
    exact .inr ⟨p,0,i,by omega,m,rfl,rfl⟩
  rintro ⟨r,y⟩ n e a
  change r=q at e
  subst r
  obtain ⟨_,j,b,rfl⟩ := incidence.mp n
  rw [later p b a]

end Bridge.Clean.Origin.Fork
