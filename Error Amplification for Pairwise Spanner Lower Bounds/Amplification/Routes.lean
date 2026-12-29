import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite simple graphs, extended distances and oriented records of selected edges. -/
open SimpleGraph Finset
namespace Amplification
open scoped Classical
noncomputable section
variable {V : Type*} {G H : SimpleGraph V} {s u t : V}

def Spans (G H : SimpleGraph V) (P : Finset (V × V)) (b : ℕ) : Prop :=
  H ≤ G ∧ ∀ p ∈ P, H.edist p.1 p.2 ≤ G.edist p.1 p.2 + b

def Uses (G : SimpleGraph V) (A : Finset (V × V)) : Prop :=
  ∀ a ∈ A, G.Adj a.1 a.2

lemma descent (h : G.Reachable s t) (hne : s ≠ t) :
    ∃ u, G.Adj s u ∧ G.dist s t = G.dist u t + 1 := by
  obtain ⟨w, hw⟩ := h.exists_walk_length_eq_dist
  cases w with
  | nil => contradiction
  | @cons x y z e w =>
    refine ⟨y,e,?_⟩
    have h₁ := e.reachable.dist_triangle_left t
    rw [dist_eq_one_iff_adj.mpr e] at h₁
    have h₂ := dist_le w
    rw [Walk.length_cons] at hw
    omega

lemma step_eq (h : G.Reachable s t) (e : G.Adj s u)
    (hd : G.dist s t = G.dist u t + 1) : G.edist s t = 1 + G.edist u t := by
  rw [← h.coe_dist_eq_edist, ← (e.symm.reachable.trans h).coe_dist_eq_edist,
    hd, Nat.cast_add, Nat.cast_one, add_comm]

lemma via_step (e : G.Adj s u) (v : V) : G.edist s v ≤ 1 + G.edist u v := by
  rw [← edist_eq_one_iff_adj.mpr e]
  exact SimpleGraph.edist_triangle

/-- One predecessor per vertex suffices to preserve all distances to a fixed root. -/
theorem bfs [Fintype V] (G : SimpleGraph V) (t : V) :
    ∃ A : Finset (V × V), Uses G A ∧ A.card ≤ Fintype.card V ∧
      ∀ H : SimpleGraph V, Uses H A → ∀ s, H.edist s t ≤ G.edist s t := by
  let S := univ.filter fun s => G.Reachable s t ∧ s ≠ t
  have step (s : V) : ∃ u, s ∈ S → G.Adj s u ∧ G.dist s t = G.dist u t + 1 := by
    by_cases h : s ∈ S
    · obtain ⟨hr,hn⟩ := (mem_filter.mp h).2
      obtain ⟨u,hu⟩ := descent hr hn
      exact ⟨u,fun _ => hu⟩
    · exact ⟨s,fun hs => (h hs).elim⟩
  choose f hf using step
  refine ⟨S.image (fun s => (s,f s)), ?_, card_image_le.trans (card_le_univ _), ?_⟩
  · intro a ha
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
    exact (hf s hs).1
  intro H hH s
  induction hd0 : G.dist s t using Nat.strong_induction_on generalizing s with
  | h d ih =>
    by_cases hr : G.Reachable s t
    · by_cases hn : s = t
      · simp [hn]
      have hs : s ∈ S := mem_filter.mpr ⟨mem_univ _,hr,hn⟩
      obtain ⟨e,hd⟩ := hf s hs
      rw [step_eq hr e hd]
      exact (via_step (hH _ (mem_image_of_mem _ hs)) t).trans
        (add_le_add_right (ih _ (by omega : G.dist (f s) t < d) _ rfl) _)
    · rw [edist_eq_top_of_not_reachable hr]
      exact le_top

/-- The source-distance labels on the oriented tails are injective (measured toward t).
A root adjacent to any such tail can serve this demand with additive cost two. -/
structure Route (G : SimpleGraph V) (s t : V) (A : Finset (V × V)) : Prop where
  valid : Uses G A
  exactPath : ∀ H : SimpleGraph V, Uses H A → H.edist s t ≤ G.edist s t
  rank : ∀ a ∈ A, G.dist a.1 t ≤ G.dist s t
  unique : Set.InjOn (fun a : V × V => G.dist a.1 t) ↑A
  reroute : ∀ a ∈ A, ∀ x, G.Adj x a.1 → G.edist s x + G.edist x t ≤ G.edist s t + 2

theorem route_exists (G : SimpleGraph V) (s t : V) :
    ∃ A, Route G s t A := by
  induction hd0 : G.dist s t using Nat.strong_induction_on generalizing s with
  | h d ih =>
    by_cases hr : G.Reachable s t
    · by_cases hn : s = t
      · subst s
        exact ⟨∅, by constructor <;> simp [Uses, Set.InjOn]⟩
      obtain ⟨u,e,hd⟩ := descent hr hn
      obtain ⟨A,R⟩ := ih _ (by omega : G.dist u t < d) _ rfl
      have lower (a) (ha : a ∈ A) : G.dist a.1 t < G.dist s t :=
        (R.rank a ha).trans_lt (by omega)
      refine ⟨insert (s,u) A, ?_, ?_, ?_, ?_, ?_⟩
      · intro a ha
        rcases mem_insert.mp ha with rfl|h
        · exact e
        · exact R.valid _ h
      · intro H h
        rw [step_eq hr e hd]
        exact (via_step (h _ (mem_insert_self ..)) t).trans
          (add_le_add_right (R.exactPath H fun a ha => h a (mem_insert_of_mem ha)) _)
      · intro a ha
        rcases mem_insert.mp ha with rfl|h
        · exact le_rfl
        · exact (lower a h).le
      · intro a ha b hb heq
        change G.dist a.1 t = G.dist b.1 t at heq
        rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
        · rfl
        · exact ((lower b hb).ne heq.symm).elim
        · exact ((lower a ha).ne heq).elim
        · exact R.unique ha hb heq
      · intro a ha x hx
        rcases mem_insert.mp ha with rfl|ha
        · change G.Adj x s at hx
          rw [edist_eq_one_iff_adj.mpr hx.symm]
          exact (add_le_add_right (via_step hx t) 1).trans_eq (by
            rw [← add_assoc, one_add_one_eq_two, add_comm])
        · calc
            _ ≤ (1 + G.edist u x) + G.edist x t := add_le_add_left (via_step e x) _
            _ = 1 + (G.edist u x + G.edist x t) := add_assoc ..
            _ ≤ 1 + (G.edist u t + 2) := add_le_add_right (R.reroute a ha x hx) _
            _ = _ := by rw [step_eq hr e hd, add_assoc]
    · exact ⟨∅, by constructor <;> simp [Uses, Set.InjOn, edist_eq_top_of_not_reachable hr]⟩

end
end Amplification
