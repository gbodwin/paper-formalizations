import Restoration.Exchange

/-! Lemma 25. A distance query returns none exactly for an unreachable
pair. The weighted formulas include all orientations of both faults. -/

namespace Restoration

open Finset

variable {V E : Type} [DecidableEq E] {G : Graph V E} {F : Finset E}
variable {x y u v z t : V} {d : ℝ} {e b : E}

/-- Interface of the external shortest-distance primitive. -/
structure Distances (G : Graph V E) (F : Finset E) where
  query : V → V → Option ℝ
  attained : ∀ ⦃x y r⦄, query x y = some r → ∃ S, Walk G x y r S ∧ Disjoint S F
  best : ∀ ⦃x y r S⦄, Walk G x y r S → Disjoint S F →
    ∃ d, query x y = some d ∧ d ≤ r

variable (H : Distances G F) (K : Distances G ∅)

def sameCheck (x y u v : V) (w d : ℝ) : Prop :=
  match H.query x u, K.query v y with
  | some a, some c => a + w + c < d
  | _, _ => False

def diffCheck (x y u v z t : V) (wb we d : ℝ) : Prop :=
  match H.query x u, K.query v z, K.query t y with
  | some a, some c, some r => a + wb + (c + we + r) < d
  | _, _, _ => False

theorem same_spec (x y u v : V) (w d : ℝ) :
    sameCheck H K x y u v w d ↔
    ∃ a c, H.query x u = some a ∧ K.query v y = some c ∧ a + w + c < d := by
  unfold sameCheck
  cases H.query x u <;> cases K.query v y <;> simp

theorem diff_spec (x y u v z t : V) (wb we d : ℝ) :
    diffCheck H K x y u v z t wb we d ↔
    ∃ a c r, H.query x u = some a ∧ K.query v z = some c ∧ K.query t y = some r ∧
      a + wb + (c + we + r) < d := by
  unfold diffCheck
  cases H.query x u <;> cases K.query v z <;> cases K.query t y <;> simp

/-- The two tests for b = e and the four tests for b ≠ e, page 16. -/
def baseTest (x y : V) (d : ℝ) (e b : E) : Prop :=
  if b = e then
    sameCheck H K x y (G.src b) (G.dst b) (G.w b) d ∨
    sameCheck H K x y (G.dst b) (G.src b) (G.w b) d
  else
    diffCheck H K x y (G.src b) (G.dst b) (G.src e) (G.dst e) (G.w b) (G.w e) d ∨
    diffCheck H K x y (G.src b) (G.dst b) (G.dst e) (G.src e) (G.w b) (G.w e) d ∨
    diffCheck H K x y (G.dst b) (G.src b) (G.src e) (G.dst e) (G.w b) (G.w e) d ∨
    diffCheck H K x y (G.dst b) (G.src b) (G.dst e) (G.src e) (G.w b) (G.w e) d

theorem same_iff (hb : b ∈ F) :
    Base G F x y d b b ↔ ∃ u v, Step G b u v ∧ sameCheck H K x y u v (G.w b) d := by
  simp only [same_spec]
  constructor
  · rintro ⟨_, u, v, a, c, P, Q, s, p, hp, q, lt, _⟩
    obtain ⟨a', ha, la⟩ := H.best p hp
    obtain ⟨c', hc, lc⟩ := K.best q (by simp)
    exact ⟨u, v, s, a', c', ha, hc, by linarith only [la, lc, lt]⟩
  · rintro ⟨u, v, s, a, c, ha, hc, lt⟩
    obtain ⟨P, p, hp⟩ := H.attained ha
    obtain ⟨Q, q, _⟩ := K.attained hc
    exact ⟨hb, u, v, a, c, P, Q, s, p, hp, q, lt, by simp⟩

theorem diff_iff (hb : b ∈ F) (he : e ∈ F) (ne : b ≠ e) :
    Base G F x y d e b ↔ ∃ u v, Step G b u v ∧
      ∃ z t, Step G e z t ∧ diffCheck H K x y u v z t (G.w b) (G.w e) d := by
  simp only [diff_spec]
  constructor
  · rintro ⟨_, u, v, a, c, P, Q, s, p, hp, q, lt, hit⟩
    have hq : e ∈ Q := by
      rcases mem_union.mp hit with ep | er
      · exact (disjoint_left.mp hp ep he).elim
      exact (mem_insert.mp er).resolve_left (Ne.symm ne)
    obtain ⟨z, t, k, r, R, S, hstep, w, w', hl, _⟩ := q.split hq
    obtain ⟨a', ha, la⟩ := H.best p hp
    obtain ⟨k', hk, lk⟩ := K.best w (by simp)
    obtain ⟨r', hr, lr⟩ := K.best w' (by simp)
    exact ⟨u, v, s, z, t, hstep, a', k', r', ha, hk, hr, by linarith only [la, lk, lr, lt, hl]⟩
  · rintro ⟨u, v, s, z, t, hstep, a, k, r, ha, hk, hr, lt⟩
    obtain ⟨P, p, hp⟩ := H.attained ha
    obtain ⟨R, w, _⟩ := K.attained hk
    obtain ⟨S, w', _⟩ := K.attained hr
    have q := (w.append hstep.single).append w'
    exact ⟨hb, u, v, a, _, P, _, s, p, hp, q, lt, by simp⟩

omit [DecidableEq E] in
theorem orientations (G : Graph V E) (b : E) (P : V → V → Prop) :
    (∃ u v, Step G b u v ∧ P u v) ↔ P (G.src b) (G.dst b) ∨ P (G.dst b) (G.src b) := by
  constructor
  · rintro ⟨u, v, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hp⟩
    · exact .inl hp
    · exact .inr hp
  · rintro (h | h)
    · exact ⟨_, _, .inl ⟨rfl, rfl⟩, h⟩
    · exact ⟨_, _, .inr ⟨rfl, rfl⟩, h⟩

/-- Lemma 25 for arbitrary nonnegative weights. Reversing x,y gives
the right-hand test. The two unit-weight increments give +1 and +2. -/
theorem lemma25 (hb : b ∈ F) (he : e ∈ F) :
    Base G F x y d e b ↔ baseTest H K x y d e b := by
  unfold baseTest
  split
  · next h =>
    subst e
    rw [same_iff H K hb, orientations]
  · next h =>
    rw [diff_iff H K hb he h, orientations, orientations, orientations, or_assoc]

open scoped Classical
noncomputable def testRow (x y : V) (d : ℝ) (e : E) : Finset E :=
  F.filter (fun b => baseTest H K x y d e b)

theorem testRow_eq (he : e ∈ F) :
    testRow H K x y d e = neighbors G F x y d e := by
  ext b
  rw [testRow, mem_filter, mem_neighbors]
  exact ⟨fun h => (lemma25 H K h.1 he).mpr h.2,
    fun h => ⟨h.1, (lemma25 H K h.1 he).mp h⟩⟩

end Restoration
