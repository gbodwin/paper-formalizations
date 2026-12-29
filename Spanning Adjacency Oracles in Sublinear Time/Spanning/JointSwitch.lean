import Spanning.TestHits
import Spanning.MatrixCount

namespace Spanning.Lower.Frame
open Finset
variable {n r p : ℕ} (F : Frame n r) (T : Program n p 0) (σ : Labels n)

/-- A switch changes only the tested column when the exchanged labels
have not been observed. -/
theorem switched_size (j : Fin r)
    (eq : respond (F.base (F.switch σ j)) T = respond (F.base σ) T) :
    (F.accepted T (F.switch σ j)).card ≤ (F.accepted T σ).card + r := by
  have sub : F.accepted T (F.switch σ j) ⊆ F.accepted T σ ∪
      ((univ : Finset (Fin r)) ×ˢ {j}) := by
    intro z m
    by_cases g : z.2 = j
    · exact mem_union_right _ (mem_product.mpr ⟨mem_univ _,mem_singleton.mpr g⟩)
    · have a := (mem_filter.mp m).2
      rw [eq,F.anchor,F.other σ g] at a
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,a⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (by simp))

open Classical in
noncomputable def correctCells (k : ℕ) : Finset (Cell r) :=
  univ.filter fun z => Correct (F.test σ z) T k true

noncomputable def shadow (k : ℕ) : Finset (Cell r) :=
  if (F.accepted T σ).card ≤ k+r then F.accepted T σ else ∅

theorem shadow_le (k : ℕ) : (F.shadow T σ k).card ≤ k+r := by
  unfold shadow
  split
  · assumption
  · simp

theorem successful_switch (k : ℕ) (z : Cell r) (m : z ∈ F.correctCells T σ k)
    (h : z ∉ F.hit σ (T.observed (F.base σ))) :
    z ∈ F.shadow T (F.switch σ z.2) k := by
  classical
  obtain ⟨a,b,d⟩ := F.avoid σ h
  have win := (mem_filter.mp m).2
  have first : respond (F.test σ z) T = respond (F.base σ) T := by
    apply observed_answer
    exact fun q sub => plant_agrees rfl q (fun e => a (sub e)) (fun e => d (sub e))
  have second : respond (F.base (F.switch σ z.2)) T = respond (F.base σ) T := by
    apply observed_answer
    intro q sub
    apply order_agrees
    intro u hu
    exact F.unseen σ (fun e => b (e.symm ▸ sub hu)) (fun e => d (e.symm ▸ sub hu))
  have size := (F.switched_size T σ z.2 second).trans
    (Nat.add_le_add_right (F.count_correct T σ win first) _)
  have must := accept_bridge (F.split σ z) (I := F.test σ z) rfl win
  rw [first] at must
  simp only [shadow,size,↓reduceIte]
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [second,F.anchor,F.column]
  exact must

/-- Joint count. At most six rows or columns are charged per probe.
Every remaining successful test transports to a sparse internal position. -/
theorem joint (k : ℕ) :
    ∑ σ : Labels n, (F.correctCells T σ k).card ≤
      Fintype.card (Labels n) * (6*p*r+(k+r)) := by
  exact transport_count (fun σ => F.correctCells T σ k)
    (fun σ => F.hit σ (T.observed (F.base σ))) (fun σ => F.shadow T σ k)
    (fun σ z => F.switch σ z.2) (fun σ z => F.invol σ z.2) _ _
    (fun σ => F.hit_count σ _ (T.observed_budget _)) (fun σ => F.shadow_le T σ k)
    (fun σ => F.successful_switch T σ k)

end Spanning.Lower.Frame
