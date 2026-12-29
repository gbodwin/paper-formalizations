import Weights

noncomputable section
set_option autoImplicit false
namespace BBW
variable {V : Type} {E : V → V → Prop} {g : Weight V} {x y : V}

/-- A topological numbering suffices. Counting predecessors allows
incomparable vertices to share a price. -/
theorem ranks [Fintype V] (dag : Acyclic E) :
    ∃ ρ : V → ℕ, (∀ x, ρ x ≤ Fintype.card V) ∧
      ∀ ⦃u v⦄, E u v → ρ u < ρ v := by
  classical
  let ancestors (a : V) := Finset.univ.filter fun b => Nonempty (Walk E b a)
  have mem (a b : V) : b ∈ ancestors a ↔ Nonempty (Walk E b a) := by
    simp [ancestors]
  refine ⟨fun a => (ancestors a).card, fun a => Finset.card_le_univ _, ?_⟩
  intro a b e
  apply Finset.card_lt_card
  constructor
  · intro c hc
    obtain ⟨p⟩ := (mem a c).mp hc
    exact (mem b c).mpr ⟨p.append (.cons e (.nil _))⟩
  · intro sub
    obtain ⟨p⟩ := (mem a b).mp (sub ((mem b b).mpr ⟨.nil _⟩))
    exact dag e p

def reduced (g : Weight V) (ρ : V → ℕ) (W : ℝ) : Weight V :=
  fun a b => g a b + W * ((ρ b : ℝ) - ρ a)

/-- Appendix A. -/
theorem telescope (g : Weight V) (ρ : V → ℕ) (W : ℝ) (p : Walk E x y) :
    p.cost (reduced g ρ W) = p.cost g + W * ((ρ y : ℝ) - ρ x) := by
  induction p with
  | nil => simp [Walk.cost]
  | cons _ _ ih => rw [Walk.cost, Walk.cost, ih]; unfold reduced; ring

theorem lemma41 (g : Weight V) (ρ : V → ℕ) (W : ℝ) (p : Path E x y) :
    Shortest (reduced g ρ W) p ↔ Shortest g p := by
  simp only [Shortest, telescope, add_le_add_iff_right]

theorem reduced_bounds [Fintype V] (pos : Positive E g) {W : ℝ}
    (mx : Greatest E g W) (ρ : V → ℕ) (bd : ∀ u, ρ u ≤ Fintype.card V)
    (inc : ∀ ⦃u v⦄, E u v → ρ u < ρ v) (e : E x y) :
    W < reduced g ρ W x y ∧ reduced g ρ W x y ≤ ((Fintype.card V : ℝ) + 1) * W := by
  have he := pos e
  have hg := mx.2 e
  have hw : 0 ≤ W := le_trans he.le hg
  have step : (ρ x : ℝ) + 1 ≤ ρ y := by exact_mod_cast inc e
  have uy : (ρ y : ℝ) ≤ Fintype.card V := by exact_mod_cast bd y
  have ux : (0 : ℝ) ≤ ρ x := Nat.cast_nonneg _
  have lo := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (ρ y : ℝ) - ρ x by linarith) hw
  have hi := mul_le_mul_of_nonneg_left
    (show (ρ y : ℝ) - ρ x ≤ Fintype.card V by linarith) hw
  unfold reduced
  constructor <;> linarith

theorem lemma42 [Fintype V] (pos : Positive E g) {W : ℝ}
    (mx : Greatest E g W) (ρ : V → ℕ) (bd : ∀ u, ρ u ≤ Fintype.card V)
    (inc : ∀ ⦃u v⦄, E u v → ρ u < ρ v) {r : ℝ} (ar : Aspect E (reduced g ρ W) r) :
    r ≤ (Fintype.card V : ℝ) + 1 := by
  obtain ⟨hp, m, M, ⟨⟨a,b,e,rfl⟩,_⟩, ⟨⟨c,d,f,rfl⟩,_⟩,rfl⟩ := ar
  have lo := (reduced_bounds pos mx ρ bd inc e).1
  have hi := (reduced_bounds pos mx ρ bd inc f).2
  apply (div_le_iff₀ (hp e)).mpr
  exact hi.trans (mul_le_mul_of_nonneg_left lo.le (add_nonneg (Nat.cast_nonneg _) zero_le_one))

/-- Definition 1.1 requires a nonempty edge set. -/
theorem theorem13 [Fintype V] (dag : Acyclic E) (ne : ∃ a b, E a b)
    (pos : Positive E g) :
    ∃ h : Weight V, Positive E h ∧ Preserves E g h ∧ Preserves E h g ∧
      ∃ r, Aspect E h r ∧ r ≤ (Fintype.card V : ℝ) + 1 := by
  obtain ⟨ρ,bd,inc⟩ := ranks dag
  obtain ⟨W,mx⟩ := (extrema ne g).2
  have ph : Positive E (reduced g ρ W) := by
    intro a b e
    exact lt_trans (lt_of_lt_of_le (pos e) (mx.2 e)) (reduced_bounds pos mx ρ bd inc e).1
  obtain ⟨r,ar⟩ := aspect_exists ne ph
  exact ⟨_,ph,(fun _ _ p => (lemma41 g ρ W p).mp),
    (fun _ _ p => (lemma41 g ρ W p).mpr),r,ar,lemma42 pos mx ρ bd inc ar⟩

/-- Universal form including edgeless graphs, via a bound on every edge pair. -/
theorem theorem13_all [Fintype V] (dag : Acyclic E) (pos : Positive E g) :
    ∃ h : Weight V, Positive E h ∧ Preserves E g h ∧ Preserves E h g ∧
      ∀ ⦃a b c d⦄, E a b → E c d → h a b ≤ ((Fintype.card V : ℝ)+1) * h c d := by
  by_cases ne : ∃ a b, E a b
  · obtain ⟨h,hp,p,q,_,⟨_,m,M,hm,hM,rfl⟩,bd⟩ := theorem13 dag ne pos
    refine ⟨h,hp,p,q,?_⟩
    intro a b c d e f
    obtain ⟨i,j,k,rfl⟩ := hm.1
    exact (hM.2 e).trans (((div_le_iff₀ (hp k)).mp bd).trans
      (mul_le_mul_of_nonneg_left (hm.2 f) (add_nonneg (Nat.cast_nonneg _) zero_le_one)))
  · exact ⟨g,pos,(fun _ _ _ => id),(fun _ _ _ => id),
      fun a b _ _ e _ => False.elim (ne ⟨a,b,e⟩)⟩
end BBW
