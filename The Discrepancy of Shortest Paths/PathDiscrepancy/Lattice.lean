import PathDiscrepancy.PlanarRate

/-! §6.1 pp. 25–27. Zero-based layer and height coordinates. ψ represents
the cumulative shift. Each candidate rise is a nonnegative integer at most D.
The grid contains an edge exactly when both endpoint tests pass. -/
namespace PathDiscrepancy.Grid
open Finset
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def nodes (L m : ℕ) : Finset Node := range L ×ˢ range m

def lattice (L m D : ℕ) : Finset Edge :=
  ((nodes L m ×ˢ range (D+1)).filter (fun e => target e ∈ nodes L m))

theorem mem_nodes {v : Node} {L m : ℕ} : v ∈ nodes L m ↔ v.1 < L ∧ v.2 < m := by
  simp [nodes]

theorem count_nodes (L m : ℕ) : (nodes L m).card = L*m := by simp [nodes]

theorem edge_iff {e : Edge} {L m D : ℕ} : e ∈ lattice L m D ↔
    (e.1 ∈ nodes L m ∧ e.2 ≤ D) ∧ target e ∈ nodes L m := by
  simp [lattice,Nat.lt_succ_iff]

def picks (ψ : ℕ → R) (b : R) (L D : ℕ) (f : ℕ → ℕ) :=
  ∀ i, i+1 < L → f i ≤ D ∧
    ∀ k ≤ D, |(f i : R) + (ψ (i+1) - ψ i) - b| ≤ |(k:R) + (ψ (i+1) - ψ i) - b| ∧
    (|(f i : R) + (ψ (i+1) - ψ i) - b| = |(k:R) + (ψ (i+1) - ψ i) - b| → f i = k)

variable {L m D B : ℕ} {ψ : ℕ → R} {b : R} {f : ℕ → ℕ}

theorem picks.small (p : picks ψ b L D f) (hd : B ≤ D) (hb : b ≤ B)
    (i : ℕ) (hi : i+1 < L) (shift : ψ i ≤ ψ (i+1)) : f i ≤ B := by
  by_contra! bad
  have lt : (B:R) < f i := Nat.cast_lt.mpr bad
  have h := ((p i hi).2 B hd).1
  rw [abs_of_nonneg (show 0 ≤ (f i:R) + (ψ (i+1)-ψ i) - b by linarith),
      abs_of_nonneg (show 0 ≤ (B:R) + (ψ (i+1)-ψ i) - b by linarith)] at h
  linarith

omit [IsStrictOrderedRing R] in
theorem picks.best (p : picks ψ b L D f) (i j : ℕ) (hi : i+1 < L) :
    Grid.best (lattice L m D) ψ b ((i,j),f i) := by
  intro e he eq
  change e.1.1 = i at eq
  obtain ⟨le,h⟩ := (p i hi).2 e.2 (edge_iff.mp he).1.2
  simp only [grade,eq]
  exact ⟨le,fun a => by rw [h a]⟩

def gridWalk (f : ℕ → ℕ) (i j : ℕ) : ℕ → List Node
  | 0 => [(i,j)]
  | d+1 => (i,j) :: gridWalk f (i+1) (j+f i) d

theorem walk_head (f : ℕ → ℕ) (i j d : ℕ) :
    (gridWalk f i j d).head? = some (i,j) := by cases d <;> rfl

theorem walk_route (p : picks ψ b L D f) (hd : B ≤ D) (hb : b ≤ B)
    (shift : ∀ i, i+1 < L → ψ i ≤ ψ (i+1))
    (i j d : ℕ) (len : i+d < L) (ht : j+d*B < m) :
    ∃ t, Ordered.route (step (nodes L m) (lattice L m D) ψ b) (i,j) t (gridWalk f i j d) := by
  induction d generalizing i j with
  | zero => exact ⟨(i,j),rfl,rfl,by simp [gridWalk]⟩
  | succ d ih =>
    have hi : i+1 < L := by omega
    have bound := p.small hd hb i hi (shift i hi)
    rw [Nat.succ_mul] at ht
    have a : (i,j) ∈ nodes L m := mem_nodes.mpr ⟨by dsimp; omega,by dsimp; omega⟩
    have c : (i+1,j+f i) ∈ nodes L m := mem_nodes.mpr ⟨hi,by dsimp; omega⟩
    have s : step (nodes L m) (lattice L m D) ψ b (i,j) (i+1,j+f i) :=
      ⟨a,c,((i,j),f i),edge_iff.mpr ⟨⟨a,(p i hi).1⟩,c⟩,rfl,rfl,p.best i j hi⟩
    obtain ⟨t,head,last,chain⟩ := ih (i+1) (j+f i) (by omega) (by omega)
    refine ⟨t,rfl,?_,?_⟩
    · rw [gridWalk]
      cases e : gridWalk f (i+1) (j+f i) d with
      | nil => simp [e] at head
      | cons v r => simpa [e] using last
    · rw [gridWalk]
      cases e : gridWalk f (i+1) (j+f i) d with
      | nil => simp [e] at head
      | cons v r =>
        simp [e] at head
        rw [e] at chain
        subst v
        exact List.isChain_cons_cons.mpr ⟨s,chain⟩

theorem first_half (p : picks ψ b L D f) (hd : B ≤ D) (hb : b ≤ B)
    (shift : ∀ i, i+1 < L → ψ i ≤ ψ (i+1)) (len : 0 < L)
    (budget : L * B ≤ m / 2) (j : ℕ) (hj : j < m / 2) :
    ∃ t, Ordered.route (step (nodes L m) (lattice L m D) ψ b) (0,j) t
      (gridWalk f 0 j (L-1)) := by
  have le := Nat.mul_le_mul_right B (Nat.sub_le L 1)
  exact walk_route p hd hb shift 0 j (L-1) (by omega) (by omega)

end PathDiscrepancy.Grid
