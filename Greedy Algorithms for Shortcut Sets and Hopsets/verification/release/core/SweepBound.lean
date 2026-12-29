import ResidualReach
namespace ShortcutRAM.Dense
open GreedyShortcuts ChainCoverFlow CanonicalSegments DirectedPaths FiniteDifferenceConstraints
open SimpleGraph LinearDistancePreservers.ConsistentTiebreaking
variable {V : Type} [Fintype V] [DecidableEq V] {G : V → V → Prop} {k r : ℕ}
variable {X : Type} [Fintype X] [DecidableEq X]

theorem path_price {R : X → X → Prop} {w : X → X → ℤ} (p : X → ℤ)
    (h : ∀ x y, R x y → p y ≤ p x + w x y) {x y : X} (q : DWalk x y) (hq : Allowed R q) :
    p y ≤ p x + weight w q := by
  induction q with
  | nil => simp [weight]
  | @cons x u y a q ih =>
    obtain ⟨ha,hq⟩ := (allowed_cons _ _ _).mp hq
    have := h _ _ ha
    have := ih hq
    rw [weight];omega

theorem cycles (ac : Acyclic G) {f : Flow G k r} (opt : f.IsMinCost) :
    NonnegativeCycles f.residual (Flow.residualPrice G) := by
  obtain ⟨p,_,ineq,_⟩ := f.exists_attained_residual_prices ac opt
  intro s t h q _ hq
  have := path_price p ineq _ hq
  omega

theorem unit_cost (ac : Acyclic G) {f : Flow G k r} (x y : Vertex V) (e : f.residual x y) :
    -1 ≤ Flow.residualPrice G x y ∧ Flow.residualPrice G x y ≤ 1 := by
  classical
  rcases e with a|a
  · have he : ChainCoverFlow.edge G x y := by
      by_contra bad
      simp [capacity,bad] at a
    rw [Flow.residualPrice_forward ac he,ChainCoverFlow.cost]
    split <;> omega
  · rw [Flow.residualPrice_backward ac (f.edge_of_positive a),ChainCoverFlow.cost]
    split <;> omega

/-- Per-sweep numerical invariants suffice even for in-place scans.
The label offset is N, with 4*N reserved for infinity. -/
structure Sweeps (R : X → X → Prop) (w : X → X → ℤ)
    (N : ℕ) (s : X) (D : ℕ → X → ℕ) : Prop where
  card : Fintype.card X = N
  initial : D 0 s = N
  lower : ∀ i, i+1 < N → ∀ v, D (i+1) v ≤ D i v
  edge : ∀ i, i+1 < N → ∀ x y, R x y → D i x < 4*N →
    (D (i+1) y : ℤ) ≤ D i x + w x y
  attained : ∀ x, D (N-1) x < 4*N → ∃ q : DWalk s x, Allowed R q ∧
    (D (N-1) x : ℤ) = N + weight w q

namespace Sweeps
variable {R : X → X → Prop} {w : X → X → ℤ} {N : ℕ} {s : X} {D : ℕ → X → ℕ}
variable (h : Sweeps R w N s D)
include h

theorem path_le (hw : ∀ x y, R x y → w x y ≤ 1)
    {x y : X} (q : DWalk x y) (hq : Allowed R q) (i : ℕ)
    (hi : i + q.length < N) (lim : D i x ≤ N+i) :
    (D (N-1) y : ℤ) ≤ D i x + weight w q ∧ D (N-1) y < 4*N := by
  induction q generalizing i with
  | @nil t =>
    have lo (j : ℕ) (hj : i ≤ j) (hj' : j < N) : D j t ≤ D i t := by
      induction j, hj using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ih => exact (h.lower j hj' _).trans (ih (by omega))
    have := lo (N-1) (by omega) (by omega)
    rw [weight];omega
  | @cons x u y a q ih =>
    rw [Walk.length_cons] at hi
    obtain ⟨ha,hq⟩ := (allowed_cons _ _ _).mp hq
    have step := h.edge i (by omega) x u ha (by omega)
    have := hw _ _ ha
    obtain ⟨le,finite⟩ := ih hq (i+1) (by omega) (by omega)
    rw [weight];omega

theorem constraints (hw : ∀ x y, R x y → w x y ≤ 1)
    (cy : NonnegativeCycles R w) (reach : ∀ x, Reachable R s x) (irr : ∀ x, ¬R x x) :
    ∀ x y, R x y → (D (N-1) y : ℤ) ≤ D (N-1) x + w x y := by
  have best {x : X} (p : DWalk s x) (hp : Allowed R p) :
      (D (N-1) x : ℤ) ≤ N + weight w p ∧ D (N-1) x < 4*N := by
    obtain ⟨q,hq,simpq,le⟩ := no_heavier_path R w cy p hp
    have len := simpq.length_lt
    rw [h.card] at len
    obtain ⟨lo,fin⟩ := h.path_le hw q hq 0 (by omega) (by rw [h.initial];omega)
    rw [h.initial] at lo
    exact ⟨lo.trans (by omega),fin⟩
  intro x y e
  obtain ⟨p,hp⟩ := reach x
  obtain ⟨q,hq,eq⟩ := h.attained x (best p hp).2
  have ne : x ≠ y := by rintro rfl; exact irr x e
  let t : DWalk x y := .cons (by simpa using ne) .nil
  have ht : Allowed R t := (allowed_cons _ _ _).mpr ⟨e,allowed_nil R _⟩
  have ub := (best (q.append t) ((allowed_append _ _ _).mpr ⟨hq,ht⟩)).1
  rw [weight_append] at ub
  simp only [t,weight] at ub
  omega
end Sweeps
end ShortcutRAM.Dense
