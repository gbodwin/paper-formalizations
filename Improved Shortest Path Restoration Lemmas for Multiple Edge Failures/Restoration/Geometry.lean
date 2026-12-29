import Restoration.Path
import Restoration.Exchange

/-! Sections 4.3 and 5. Unit augmentations overlap by one edge.
Weighted augmentations abut. Their separation is handled with a
single overlap parameter, measured in units of length. -/

namespace Restoration

open Finset

variable {V E : Type} [DecidableEq E] {G : Graph V E}
variable {p : Path G} {F : Finset E} {x y u : V} {d δ : ℝ} {e b : E}

theorem Walk.fault_cost {S : Finset E} (w : Walk G x y d S)
    (bad : ¬ Disjoint S F) (lb : ∀ e, δ ≤ G.w e) : δ ≤ d := by
  obtain ⟨b, _, _, _, _, _, _, _, _, a, _, c, hlen, _⟩ := w.first bad
  linarith only [a.nn, c.nn, lb b, hlen]

/-- A fault-free prefix to a vertex of the shortcut. We do not require
that the next edge of this particular witness be the designated fault. -/
def Access (G : Graph V E) (F : Finset E) (x y : V) (d : ℝ) (u : V) : Prop :=
  ∃ a c A C, Walk G x u a A ∧ Disjoint A F ∧ Walk G u y c C ∧ a + c < d

def AtFault (G : Graph V E) (F : Finset E) (x y : V) (d : ℝ) (b : E) : Prop :=
  Access G F x y d (G.src b) ∨ Access G F x y d (G.dst b)

theorem Base.atFault (h : Base G F x y d e b) : AtFault G F x y d b := by
  obtain ⟨_, u, v, a, c, A, C, s, p, f, q, lt, _⟩ := h
  have ha : Access G F x y d u :=
    ⟨a, _, A, _, p, f, .cons s q, by rwa [← add_assoc]⟩
  rcases s with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact .inl ha
  · exact .inr ha

theorem Access.short (h : Access G F x y d u) (valid : Bound G F x y d)
    (lb : ∀ e, δ ≤ G.w e) :
    ∃ a A, Walk G x u a A ∧ Disjoint A F ∧ a + δ < d := by
  obtain ⟨a, c, A, C, w, f, z, lt⟩ := h
  have bad : ¬ Disjoint C F := fun hc =>
    lt.not_ge (valid (w.append z) (disjoint_union_left.mpr ⟨f, hc⟩))
  exact ⟨a, A, w, f, (add_le_add le_rfl (z.fault_cost bad lb)).trans_lt lt⟩

inductive Side where
  | left
  | right

/-- Monotone intervals of a single path, with the specified overlap.
Only indices below m denote augmented subpaths. -/
structure Rows (p : Path G) (δ : ℝ) where
  m : ℕ
  l : ℕ → ℕ
  r : ℕ → ℕ
  ord : ∀ i < m, l i ≤ r i
  top : ∀ i < m, r i ≤ p.n
  ml : ∀ i j, i ≤ j → j < m → l i ≤ l j
  mr : ∀ i j, i ≤ j → j < m → r i ≤ r j
  join : ∀ i, i+1 < m → p.coord (r i) = p.coord (l (i+1)) + δ

namespace Rows

variable (B : Rows p δ) (s : Side) {i j : ℕ}

def start (i : ℕ) : ℕ := match s with
  | .left => B.l i
  | .right => B.r i

def stop (i : ℕ) : ℕ := match s with
  | .left => B.r i
  | .right => B.l i

def size (i : ℕ) : ℝ := p.width (B.l i) (B.r i)

def Light (i : ℕ) : Prop := match s with
  | .right => i+1 < B.m ∧ B.size i ≤ B.size (i+1)
  | .left => 0 < i ∧ B.size i ≤ B.size (i-1)

def Sees (F : Finset E) (i : ℕ) (u : V) : Prop :=
  Access G F (p.atV (B.start s i)) (p.atV (B.stop s i)) (B.size i) u

def Pair (F : Finset E) (i : ℕ) (b : E) : Prop :=
  i < B.m ∧ b ∈ F ∧ B.Light s i ∧
    (B.Sees s F i (G.src b) ∨ B.Sees s F i (G.dst b))

theorem valid (h : p.Valid F 0 p.n) (hi : i < B.m) :
    Bound G F (p.atV (B.start s i)) (p.atV (B.stop s i)) (B.size i) := by
  have hv := (h.sub (Nat.zero_le _) (B.ord i hi) (B.top i hi) le_rfl).2
  cases s
  · exact hv
  · exact hv.rev

omit [DecidableEq E] in
theorem start_le (hi : i < B.m) : B.start s i ≤ p.n := by
  cases s
  · exact (B.ord i hi).trans (B.top i hi)
  · exact B.top i hi

omit [DecidableEq E] in
theorem start_mono (h : i ≤ j) (hj : j < B.m) : B.start s i ≤ B.start s j := by
  cases s
  · exact B.ml i j h hj
  · exact B.mr i j h hj

/-- The two boundary widths, each adjusted by the overlap, fit
between the selected ends of nonconsecutive light intervals. -/
theorem separation (hj : j < B.m) (gap : i+2 ≤ j)
    (hiL : B.Light s i) (hjL : B.Light s j) :
    B.size i + B.size j ≤ p.width (B.start s i) (B.start s j) + δ + δ := by
  cases s with
  | right =>
    have le := p.coord_mono (B.mr (i+1) (j-1) (by omega) (by omega))
      (B.top _ (by omega))
    have x := B.join i (by omega)
    have y := B.join (j-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at y
    have z := hiL.2
    simp only [start, size, Path.width] at z ⊢
    linarith only [x, y, z, le]
  | left =>
    have le := p.coord_mono (B.ml (i+1) (j-1) (by omega) (by omega))
      ((B.ord _ (by omega)).trans (B.top _ (by omega)))
    have x := B.join i (by omega)
    have y := B.join (j-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at y
    have z := hjL.2
    simp only [start, size, Path.width] at z ⊢
    linarith only [x, y, z, le]

theorem clash (h : p.Valid F 0 p.n) (lb : ∀ e, δ ≤ G.w e)
    (hj : j < B.m) (gap : i+2 ≤ j)
    (hiL : B.Light s i) (hjL : B.Light s j)
    (a : B.Sees s F i u) (c : B.Sees s F j u) : False := by
  have hi : i < B.m := by omega
  obtain ⟨_, _, w, fw, lw⟩ := Access.short a (B.valid s h hi) lb
  obtain ⟨_, _, z, fz, lz⟩ := Access.short c (B.valid s h hj) lb
  have hv := (h.sub (Nat.zero_le _) (B.start_mono s (by omega : i ≤ j) hj)
    (B.start_le s hj) le_rfl).2
  have upper := hv (w.append z.rev) (disjoint_union_left.mpr ⟨fw, fz⟩)
  linarith only [upper, lw, lz, B.separation s hj gap hiL hjL]

end Rows
end Restoration
