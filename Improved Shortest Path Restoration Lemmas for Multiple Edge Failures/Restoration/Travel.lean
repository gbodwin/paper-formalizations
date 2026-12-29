import Restoration.Rails

namespace Restoration.Net
open Finset
noncomputable section
variable {C : Type} [DecidableEq C] (B : Net C)

def Travel (D : Finset B.E) (i j cost : ℕ) : Prop :=
  ∃ S, Walk B.graph (B.node i) (B.node j) cost S ∧ Disjoint S D

def laneOf : B.E → B.Lane
  | .inl (m,_) => m.2
  | .inr _ => 0

variable {B} {D : Finset B.E} {i j l a b : ℕ}

theorem Travel.join (h : B.Travel D i j a) (g : B.Travel D j l b) :
    B.Travel D i l (a+b) := by
  obtain ⟨_, p, f⟩ := h
  obtain ⟨_, q, z⟩ := g
  exact ⟨_, by rw [Nat.cast_add]; exact p.append q, disjoint_union_left.mpr ⟨f,z⟩⟩

theorem Travel.rev (h : B.Travel D i j a) : B.Travel D j i a := by
  obtain ⟨_, p, free⟩ := h
  exact ⟨_, p.rev, free⟩

theorem Travel.bound (h : B.Travel D i j a) (v : B.outer.Valid D (2*i) (2*j)) :
    2*j ≤ 2*i+a := by
  obtain ⟨_, p, f⟩ := h
  have hb := v.2
  change Bound B.graph D (B.atIndex (2*i)) (B.atIndex (2*j))
    (((2*j : ℕ) : ℝ) - ((2*i : ℕ) : ℝ)) at hb
  rw [B.even_at, B.even_at] at hb
  have le := sub_le_iff_le_add'.mp (hb p f)
  exact_mod_cast le

variable (B)

omit [DecidableEq C] in
theorem lane_exists (small : D.card ≤ B.r) : ∃ t : B.Lane, t ∉ D.image B.laneOf := by
  by_contra! all
  have h : (univ : Finset B.Lane) ⊆ D.image B.laneOf := fun t _ => all t
  have lt := (card_le_card h).trans card_image_le
  simp only [card_univ, Lane, Fintype.card_fin] at lt
  omega

theorem link (t : B.Lane) (free : t ∉ D.image B.laneOf) (hi : i ≤ B.n) :
    B.Travel D i (i+1) 2 := by
  let m : B.Mid := (⟨i, by omega⟩, t)
  have untouched : ∀ s, (Sum.inl (m,s) : B.E) ∉ D :=
    fun _ he => free (mem_image.mpr ⟨_,he,rfl⟩)
  have q : Step B.graph (.inl (m,false)) (B.node i) (.inr m) := .inl ⟨rfl,rfl⟩
  have z : Step B.graph (.inl (m,true)) (.inr m) (B.node (i+1)) := .inl ⟨rfl,rfl⟩
  have h := q.single.append z.single
  have cost : ((2 : ℕ) : ℝ) = 1 + 1 := by simp; linarith
  exact ⟨_, by rw [cost]; exact h, disjoint_union_left.mpr
    ⟨disjoint_singleton_left.mpr (untouched false), disjoint_singleton_left.mpr (untouched true)⟩⟩

/-- Arbitrary deletions are permitted, including on the opposite half of
the designated outer path. One surviving lane suffices for every link. -/
theorem protected_walk (small : D.card ≤ B.r) (le : i ≤ j) (top : j ≤ B.n) :
    B.Travel D i j (2*(j-i)) := by
  obtain ⟨t,free⟩ := B.lane_exists small
  induction j, le using Nat.le_induction with
  | base =>
    exact ⟨∅, by simpa using (Walk.nil (G := B.graph) (B.node i)), by simp⟩
  | succ j ij ih =>
    have h := (ih (by omega)).join (B.link t free (by omega : j ≤ B.n))
    rw [show 2*(j+1-i) = 2*(j-i)+2 by omega]
    exact h

theorem chord {c : C} (free : Sum.inr c ∉ D) :
    B.Travel D (B.left c) (B.right c) 1 := by
  have h : Step B.graph (.inr c) (B.node (B.left c)) (B.node (B.right c)) :=
    .inl ⟨rfl,rfl⟩
  exact ⟨_, by rw [Nat.cast_one]; exact h.single, disjoint_singleton_left.mpr free⟩

end
end Restoration.Net
