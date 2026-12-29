import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pages 10–12. The two sides are encoded by false (left) and true
(right). Graph pruning and boundaries can only remove available steps.
The score is applied before summing the steps, so a forward step followed
by a reverse step along the same axis is included. -/
namespace OptimalInner.Outer

structure Vertex where
  side : Bool
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

def allowed (r u : ℤ) := r ≤ 2*u ∧ u ≤ r

def advance (p : Vertex) (w : ℤ) : Vertex :=
  if p.side then ⟨false, p.x, p.y+w, p.z+w^2⟩ else ⟨true, p.x+w, p.y, p.z+w^2⟩

def Adj (r : ℤ) (p q : Vertex) : Prop :=
  ∃ w, allowed r w ∧ (q = advance p w ∨ p = advance q w)

theorem symm {r : ℤ} {p q : Vertex} (e : Adj r p q) : Adj r q p := by
  obtain ⟨w,hw,h⟩ := e
  exact ⟨w,hw,h.symm⟩

theorem side_advance (p : Vertex) (w : ℤ) : (advance p w).side = !p.side := by
  cases p with | mk b x y z => cases b <;> rfl

theorem side_adj {r : ℤ} {p q : Vertex} (e : Adj r p q) : q.side = !p.side := by
  obtain ⟨w,_,rfl | rfl⟩ := e
  · exact side_advance ..
  · rw [side_advance, Bool.not_not]

theorem loopless (r : ℤ) (p : Vertex) : ¬Adj r p p := by
  intro h
  have e := side_adj h
  cases hp : p.side <;> simp [hp] at e

def coord (x y : ℤ) (b : Bool) : ℤ := if b then y else x

def score (x y : ℤ) (p : Vertex) := 2*x*p.x + 2*y*p.y - p.z

def follow (x y : ℤ) (p : Vertex) := advance p (coord x y p.side)

def track (x y : ℤ) (p : Vertex) : ℕ → Vertex
  | 0 => p
  | i+1 => follow x y (track x y p i)

def Walk (r : ℤ) (π : ℕ → Vertex) (n : ℕ) := ∀ i < n, Adj r (π i) (π (i+1))

theorem coord_ok {r x y : ℤ} (hx : allowed r x) (hy : allowed r y) (b : Bool) :
    allowed r (coord x y b) := by cases b; exact hx; exact hy

theorem walk_track {r x y : ℤ} (hx : allowed r x) (hy : allowed r y)
    (p : Vertex) (n : ℕ) : Walk r (track x y p) n := by
  intro i _
  exact ⟨_, coord_ok hx hy _, Or.inl rfl⟩

theorem advance_diff (x y w : ℤ) (p : Vertex) :
    score x y (advance p w) = score x y p + w*(2*coord x y p.side-w) := by
  unfold score advance coord
  cases h : p.side <;> simp <;> ring

theorem score_next (x y : ℤ) (p : Vertex) (i : ℕ) :
    score x y (track x y p (i+1)) =
    score x y (track x y p i) + (coord x y (track x y p i).side)^2 := by
  rw [track, follow, advance_diff]
  ring

theorem step_bound {r x y : ℤ} {p q : Vertex}
    (hr : 0 < r) (hx : allowed r x) (hy : allowed r y) (h : Adj r p q) :
    score x y q ≤ score x y p + (coord x y p.side)^2 ∧
    (score x y q = score x y p + (coord x y p.side)^2 → q = follow x y p) := by
  obtain ⟨w,hw,h | h⟩ := h
  · subst q
    rw [advance_diff]
    constructor
    · nlinarith [sq_nonneg (w-coord x y p.side)]
    · intro he
      have eq : w = coord x y p.side := by
        by_contra hn
        nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
      rw [eq]
      rfl
  · subst p
    have h₁ := coord_ok hx hy q.side
    have h₂ := coord_ok hx hy (advance q w).side
    have hp : 0 < coord x y (advance q w).side := by linarith [h₂.1]
    have hn : 0 ≤ w*(2*coord x y q.side-w) :=
      mul_nonneg (by linarith [hw.1]) (by linarith [hw.2,h₁.1])
    have hs : score x y q < score x y (advance q w) +
        (coord x y (advance q w).side)^2 := by
      rw [advance_diff]
      linarith [sq_pos_of_pos hp]
    exact ⟨hs.le, fun h => False.elim (hs.ne h)⟩

theorem compare {r x y : ℤ} (hr : 0 < r) (hx : allowed r x) (hy : allowed r y)
    (π : ℕ → Vertex) (n : ℕ) (walk : Walk r π n) :
    (π n).side = (track x y (π 0) n).side ∧
    score x y (π n) ≤ score x y (track x y (π 0) n) ∧
    (score x y (π n) = score x y (track x y (π 0) n) →
      ∀ i ≤ n, π i = track x y (π 0) i) := by
  induction n with
  | zero =>
    refine ⟨rfl, le_rfl, ?_⟩
    intro _ i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    rfl
  | succ n ih =>
    obtain ⟨side,le,eq⟩ := ih (fun i hi => walk i (by omega))
    have e := walk n (Nat.lt_succ_self n)
    obtain ⟨bound,tight⟩ := step_bound hr hx hy e
    rw [side] at bound tight
    refine ⟨?_, ?_, ?_⟩
    · rw [side_adj e, side, track, follow, side_advance]
    · rw [score_next]; linarith
    · intro h i hi
      rw [score_next] at h
      have all := eq (by linarith)
      rcases Nat.eq_or_lt_of_le hi with he | hl
      · rw [he, tight (by linarith), all n le_rfl, track]
      · exact all i (by omega)

theorem increasing {r x y : ℤ} (hr : 0 < r) (hx : allowed r x) (hy : allowed r y)
    (p : Vertex) : StrictMono (fun i => score x y (track x y p i)) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [score_next]
  have hp : 0 < coord x y (track x y p i).side := by
    linarith [(coord_ok hx hy (track x y p i).side).1]
  exact lt_add_of_pos_right _ (sq_pos_of_pos hp)

/-- Claim 4.4 for any retained track, including comparison with strictly
shorter walks and any edge-pruned subgraph where the track survives. -/
theorem unique_shortest {r x y : ℤ} (hr : 0 < r) (hx : allowed r x) (hy : allowed r y)
    {p : Vertex} {π : ℕ → Vertex} {m n : ℕ}
    (walk : Walk r π m) (start : π 0 = p) (stop : π m = track x y p n) (short : m ≤ n) :
    m = n ∧ ∀ i ≤ n, π i = track x y p i := by
  obtain ⟨-,le,eq⟩ := compare hr hx hy π m walk
  rw [start] at le eq
  rw [stop] at le
  have mn := short.antisymm ((increasing hr hx hy p).le_iff_le.mp le)
  subst m
  exact ⟨rfl, eq (congrArg (score x y) stop)⟩

end OptimalInner.Outer
