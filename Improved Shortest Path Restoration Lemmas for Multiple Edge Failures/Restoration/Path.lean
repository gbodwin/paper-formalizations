import Restoration.Walk

/-! The path is a finite sequence of steps, represented by positions
0 through n. Coordinates are cumulative edge lengths. A link is a
singleton only inside the path, so the empty graph admits length zero. -/

namespace Restoration

open Finset

variable {V E : Type} [DecidableEq E] {G : Graph V E}

structure Path (G : Graph V E) where
  n : ℕ
  atV : ℕ → V
  coord : ℕ → ℝ
  link : ℕ → Finset E
  step : ∀ i, i < n → ∃ e, link i = {e} ∧ Step G e (atV i) (atV (i+1)) ∧
    coord (i+1) = coord i + G.w e

namespace Path

variable (p : Path G) {i j k l : ℕ} {F D : Finset E}

def width (i j : ℕ) := p.coord j - p.coord i

def Intact (F : Finset E) (i j : ℕ) : Prop :=
  ∀ a, i ≤ a → a < j → Disjoint (p.link a) F

def Valid (F : Finset E) (i j : ℕ) : Prop :=
  p.Intact F i j ∧ Bound G F (p.atV i) (p.atV j) (p.width i j)

/-- Definition 1, with no restriction to a previously chosen failure set. -/
def Replacement (f i j : ℕ) : Prop := ∃ D, D.card ≤ f ∧ p.Valid D i j

variable {p}

omit [DecidableEq E] in
theorem Intact.sub (h : p.Intact F i j) (a : i ≤ k) (b : l ≤ j) : p.Intact F k l :=
  fun _ hk hl => h _ (a.trans hk) (hl.trans_le b)

omit [DecidableEq E] in
theorem Intact.mono (h : p.Intact F i j) (s : D ⊆ F) : p.Intact D i j :=
  fun _ hk hl => Disjoint.mono_right s (h _ hk hl)

theorem Intact.walk (h : p.Intact F i j) (a : i ≤ j) (b : j ≤ p.n) :
    ∃ S, Walk G (p.atV i) (p.atV j) (p.width i j) S ∧ Disjoint S F := by
  induction j, a using Nat.le_induction with
  | base => exact ⟨∅, by simpa [width] using (Walk.nil (G := G) (p.atV i)), by simp⟩
  | succ j ij ih =>
    obtain ⟨S, w, free⟩ := ih (h.sub le_rfl (Nat.le_succ _)) (by omega)
    obtain ⟨e, link, s, len⟩ := p.step j b
    have edge := h j ij (Nat.lt_succ_self _)
    rw [link] at edge
    have hl : p.width i (j+1) = p.width i j + G.w e := by
      unfold width
      rw [len]
      linarith
    rw [hl]
    exact ⟨_, w.append s.single, disjoint_union_left.mpr ⟨free, edge⟩⟩

theorem Valid.sub (h : p.Valid F i j) (a : i ≤ k) (b : k ≤ l) (c : l ≤ j) (d : j ≤ p.n) :
    p.Valid F k l := by
  obtain ⟨_, w, hw⟩ := (h.1.sub le_rfl (b.trans c)).walk a (by omega)
  obtain ⟨_, z, hz⟩ := (h.1.sub (a.trans b) le_rfl).walk c d
  have hlen : p.width i j = p.width i k + p.width k l + p.width l j := by
    unfold width
    linarith
  exact ⟨h.1.sub a c, (hlen ▸ h.2 : Bound G F (p.atV i) (p.atV j)
    (p.width i k + p.width k l + p.width l j)).subpath w hw z hz⟩

theorem Replacement.sub {f : ℕ} (h : p.Replacement f i j)
    (a : i ≤ k) (b : k ≤ l) (c : l ≤ j) (d : j ≤ p.n) :
    p.Replacement f k l := by
  obtain ⟨D, hd, hv⟩ := h
  exact ⟨D, hd, hv.sub a b c d⟩

theorem coord_mono (p : Path G) (a : i ≤ j) (b : j ≤ p.n) : p.coord i ≤ p.coord j := by
  have h : p.Intact ∅ i j := fun _ _ _ => by simp
  obtain ⟨_, w, _⟩ := h.walk a b
  exact sub_nonneg.mp w.nn

omit [DecidableEq E] in
theorem unit_step (p : Path G) (unit : UnitWeights G) (a : i < p.n) :
    p.coord (i+1) = p.coord i + 1 := by
  obtain ⟨e, _, _, h⟩ := p.step i a
  rw [h, unit e]

theorem empty_valid (p : Path G) (i : ℕ) (F : Finset E) : p.Valid F i i :=
  ⟨fun _ hi hj => False.elim (by omega), fun _ _ w _ => by simpa [width] using w.nn⟩

theorem unit_valid (p : Path G) (unit : UnitWeights G)
    (h : p.Valid F 0 p.n) (a : i < p.n) : p.Valid ∅ i (i+1) := by
  have hv := h.sub (Nat.zero_le _) (Nat.le_succ i) a le_rfl
  have hw : p.width i (i+1) = 1 := by rw [width, p.unit_step unit a]; linarith
  have ne : p.atV i ≠ p.atV (i+1) := by
    intro he
    have hb := hv.2
    rw [he, hw] at hb
    have := hb (.nil _) (by simp)
    linarith
  refine ⟨fun _ _ _ => by simp, ?_⟩
  rw [hw]
  exact fun _ _ w _ => w.nonempty_lb unit ne

theorem unit_width (p : Path G) (unit : UnitWeights G) (a : i ≤ j) (b : j ≤ p.n) :
    ∃ m : ℕ, p.width i j = m := by
  have h : p.Intact ∅ i j := fun _ _ _ => by simp
  obtain ⟨_, w, _⟩ := h.walk a b
  exact w.unitLength unit

/-- A partition of an interval into exactly q pieces, with repetitions
of an endpoint allowed to express padding. -/
def Partition (p : Path G) (q r i j : ℕ) : Prop :=
  ∃ cut : ℕ → ℕ, cut 0 = i ∧ cut q = j ∧
    ∀ a < q, cut a ≤ cut (a+1) ∧ p.Replacement r (cut a) (cut (a+1))

theorem Partition.more_faults {q r r' : ℕ} (h : p.Partition q r i j) (le : r ≤ r') :
    p.Partition q r' i j := by
  obtain ⟨cut, h0, hq, hs⟩ := h
  refine ⟨cut, h0, hq, ?_⟩
  intro a ha
  obtain ⟨ord, D, card, hv⟩ := hs a ha
  exact ⟨ord, D, card.trans le, hv⟩

theorem Partition.pad {q r : ℕ} (h : p.Partition q r i j) :
    p.Partition (q+1) r i j := by
  obtain ⟨cut, h0, hq, hs⟩ := h
  refine ⟨fun n => cut (min n q), by simpa using h0, by simpa using hq, ?_⟩
  intro a ha
  dsimp only
  rw [min_eq_left (by omega : a ≤ q)]
  by_cases lt : a < q
  · rw [min_eq_left lt]
    exact hs a lt
  · have eq : a = q := by omega
    subst a
    rw [min_eq_right (Nat.le_succ _)]
    exact ⟨le_rfl, ∅, by simp, p.empty_valid _ _⟩

end Path

/-- Definition 10. The ambient finite graph varies along with the path. -/
def Restorable (f q r : ℕ) : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E},
    UnitWeights G → ∀ p : Path G, p.Replacement f 0 p.n → p.Partition q r 0 p.n

theorem remark11 {f q r : ℕ} (h : Restorable f q r) :
    Restorable f (q+1) r ∧ Restorable f q (r+1) := by
  constructor
  · intro V E _ _ _ G u p hp
    exact (h u p hp).pad
  · intro V E _ _ _ G u p hp
    exact (h u p hp).more_faults (Nat.le_succ _)

end Restoration
