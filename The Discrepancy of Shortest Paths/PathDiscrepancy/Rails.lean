import PathDiscrepancy.Slabs

/-! Appendix A. An integer-column drawing with horizontal rails of width
two and diagonals between consecutive heights in the same slab. -/
namespace PathDiscrepancy.Diagram
open Grid
variable {V : Type*} {X Y : V → ℕ} {a : V → V → Prop} {u v p q : V}
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def rail (X Y : V → ℕ) (u v : V) := X v = X u+2 ∧ Y v = Y u
def diagonal (X Y : V → ℕ) (u v : V) :=
  X v = X u+1 ∧ (Y v = Y u+1 ∨ Y u = Y v+1)

structure Layout (a : V → V → Prop) (X Y : V → ℕ) : Prop where
  inj : ∀ u v, X u = X v → Y u = Y v → u = v
  shape : ∀ u v, a u v → rail X Y u v ∨ diagonal X Y u v
  middle : ∀ u v, a u v → rail X Y u v → ∀ w, X w = X u+1 → Y w ≠ Y u
  meet : ∀ u v p q, a u v → a p q → diagonal X Y u v → diagonal X Y p q →
    X u = X p → u = p ∨ v = q

def track (R : Type*) [NatCast R] (X Y : V → ℕ) (u v : V) (j : ℕ) : R :=
  if j = X u then (Y u : R) else Y v

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem rail_value (h : rail X Y u v) (j : ℕ) (t : R) :
    sample (track R X Y u v) j t = Y u := by
  simp only [sample,track,h.2,ite_self,mix]
  ring

omit [IsStrictOrderedRing R] in
theorem diagonal_value (h : diagonal X Y u v) {j : ℕ} {t : R}
    (op : openArc (X u) (X v) j t) :
    j = X u ∧ 0 < t ∧ sample (track R X Y u v) j t = mix (Y u : R) (Y v) t := by
  obtain ⟨l,r,_,_,s⟩ := op
  rw [h.1] at r
  have eq : j = X u := by omega
  refine ⟨eq,s.resolve_left (by omega),?_⟩
  simp [sample,track,eq]

theorem no_integer {i j z : ℕ} {t : R} (a : 0 < t) (b : t < 1)
    (h : j = i+1 ∨ i = j+1) : mix (i:R) j t ≠ z := by
  intro eq
  unfold mix at eq
  rcases h with rfl|rfl
  · rw [Nat.cast_add,Nat.cast_one] at eq
    have l : i < z := (Nat.cast_lt (α := R)).mp (by nlinarith)
    have u : z < i+1 := (Nat.cast_lt (α := R)).mp (by rw [Nat.cast_add,Nat.cast_one]; nlinarith)
    omega
  rw [Nat.cast_add,Nat.cast_one] at eq
  have l : j < z := (Nat.cast_lt (α := R)).mp (by nlinarith)
  have u : z < j+1 := (Nat.cast_lt (α := R)).mp (by rw [Nat.cast_add,Nat.cast_one]; nlinarith)
  omega

theorem diagonal_not_rail {j : ℕ} {t : R} (d : diagonal X Y u v) (f : rail X Y p q)
    (op : openArc (X u) (X v) j t) :
    sample (track R X Y u v) j t ≠ sample (track R X Y p q) j t := by
  obtain ⟨_,pos,eq⟩ := diagonal_value d op
  rw [eq,rail_value f]
  exact no_integer pos op.2.2.2.1 d.2

theorem Layout.intersections (g : Layout a X Y) (uv : a u v) (pq : a p q)
    {j : ℕ} {t : R} (first : openArc (X u) (X v) j t) (second : openArc (X p) (X q) j t)
    (eq : sample (track R X Y u v) j t = sample (track R X Y p q) j t) :
    u = p ∧ v = q := by
  rcases g.shape _ _ uv with f|d <;> rcases g.shape _ _ pq with b|e
  · rw [rail_value f,rail_value b] at eq
    have y : Y u = Y p := Nat.cast_injective eq
    obtain ⟨l,r,_⟩ := first
    obtain ⟨m,n,_⟩ := second
    rw [f.1] at r
    rw [b.1] at n
    have same : X u = X p := by
      rcases lt_trichotomy (X u) (X p) with h|h|h
      · exact (g.middle _ _ uv f p (by omega) y.symm).elim
      · exact h
      exact (g.middle _ _ pq b u (by omega) y).elim
    exact ⟨g.inj _ _ same y,g.inj _ _ (by rw [f.1,b.1,same]) (by rw [f.2,b.2,y])⟩
  · exact (diagonal_not_rail e f second eq.symm).elim
  · exact (diagonal_not_rail d b first eq).elim
  obtain ⟨l,pos,left⟩ := diagonal_value d first
  obtain ⟨r,_,right⟩ := diagonal_value e second
  rw [left,right] at eq
  unfold mix at eq
  have x := l.symm.trans r
  have z : X v = X q := by rw [d.1,e.1,x]
  rcases g.meet _ _ _ _ uv pq d e x with m|m
  · subst p
    exact ⟨rfl,g.inj _ _ z (Nat.cast_injective
      (mul_left_cancel₀ pos.ne' (add_left_cancel eq)))⟩
  subst q
  exact ⟨g.inj _ _ x (Nat.cast_injective
    (mul_left_cancel₀ (sub_pos.mpr first.2.2.2.1).ne' (add_right_cancel eq))),rfl⟩

theorem Layout.plane (g : Layout a X Y) (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    Polygonal a X (fun u => (Y u : R)) (track R X Y) := by
  refine ⟨fun u v x y => g.inj _ _ x (Nat.cast_injective y),?_,?_,?_⟩
  · intro u v h
    have lt : X u < X v := by
      rcases g.shape _ _ h with ⟨f,_⟩|⟨d,_⟩ <;> omega
    exact ⟨lt,by simp [track],by simp [track,lt.ne']⟩
  · intro u v h w op
    have lt := op.2.2.2.2.resolve_right (lt_irrefl _)
    have up := op.2.1
    rcases g.shape _ _ h with f|d
    · rw [rail_value f]
      intro eq
      exact g.middle _ _ h f w (by rw [f.1] at up; omega) (Nat.cast_injective eq.symm)
    rw [d.1] at up
    omega
  exact fun _ _ _ _ uv pq _ _ => g.intersections uv pq

theorem Layout.pull {W : Type*} (g : Layout a X Y) {i : W → V} (hi : Function.Injective i) :
    Layout (fun u v => a (i u) (i v)) (X ∘ i) (Y ∘ i) where
  inj _ _ x y := hi (g.inj _ _ x y)
  shape _ _ := g.shape _ _
  middle _ _ e f w := g.middle _ _ e f (i w)
  meet _ _ _ _ e f d b x := (g.meet _ _ _ _ e f d b x).imp (fun h => hi h) (fun h => hi h)

end PathDiscrepancy.Diagram
