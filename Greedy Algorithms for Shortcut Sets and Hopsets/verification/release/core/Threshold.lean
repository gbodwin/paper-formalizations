import Comparison
namespace GreedyShortcuts.Completion
open Finset DirectedPaths WeightedPaths WeightedGreedy
open GraphGreedy (contribution contribution_mono contribution_le)
open scoped NNReal
variable {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
variable (G : V → V → Prop) (w : V → V → ℝ≥0)

noncomputable def active (β : ℕ) :=
  (candidates G).filter fun d => β < hopDistance G w d.1 d.2

/-- Lemma 4.3 in denominator-free form. Δ can be any upper bound on
the one-choice savings, in particular the maximum over all candidates. -/
theorem threshold (β B Δ : ℕ)
    (unique : ∀ s t, Reachable G s t → ∃ p : DWalk s t, UniqueShortest G w p)
    (bundle : Finset α → Finset (V × V)) (key : V × V → α)
    (mem : ∀ J e, e ∈ bundle J ↔ key e ∈ J)
    (same : ∀ a b, key a = key b → s(a.1,a.2) = s(b.1,b.2))
    (J : Finset α) (hJ : bundle J ⊆ candidates G)
    (bound : ∀ s t, Reachable G s t → cost G w (bundle J) (s,t) ≤ B)
    (best : ∀ e ∈ J, potential G w β ∅ - potential G w β (bundle {e}) ≤ Δ) :
    potential G w β ∅ ≤ (active G w β).card * B + J.card * Δ := by
  let Q := candidates G
  let f := fun d : V × V => contribution β (hopDistance G w d.1 d.2)
  let g := fun e d => contribution β (cost G w (bundle {e}) d)
  have h0 : potential G w β ∅ = ∑ d ∈ Q, f d := by
    simp only [potential,WeightedProgress.augment_empty_eq,augmentWeight_empty,Q,f]
  have drops (e : α) (he : e ∈ J) :
      (∑ d ∈ Q, (f d - g e d)) ≤ Δ := by
    have hs : bundle {e} ⊆ bundle J := by
      intro a ha
      exact (mem _ _).mpr (singleton_subset_iff.mpr he ((mem _ _).mp ha))
    have hm (d : V × V) (hd : d ∈ Q) : g e d ≤ f d := by
      have hx := hopDistance_augment_mono G w (empty_subset _) (hs.trans hJ)
        (empty_subset _) ((mem_candidates G d).mp hd).2
      rw [WeightedProgress.augment_empty_eq,augmentWeight_empty] at hx
      exact contribution_mono β hx
    rw [sum_tsub_distrib Q hm,← h0]
    exact best e he
  have row (d : V × V) (hd : d ∈ Q) :
      f d ≤ (if β < hopDistance G w d.1 d.2 then B else 0) +
        ∑ e ∈ J, (f d - g e d) := by
    split
    · rename_i ha
      have hr := ((mem_candidates G _).mp hd).2
      obtain ⟨p,hp⟩ := unique _ _ hr
      have hf : f d = hopDistance G w d.1 d.2 := by simp [f,contribution,ha]
      rw [hf]
      exact (distinct_savings G w bundle key mem same J hJ d p hp).trans
        (Nat.add_le_add (bound _ _ hr) (sum_le_sum fun e _ =>
          Nat.sub_le_sub_left (contribution_le β _) _))
    · rename_i ha
      simp [f,contribution,ha]
  rw [h0]
  refine (sum_le_sum row).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,sum_comm]
  exact Nat.add_le_add (Nat.le_refl _) ((sum_le_sum drops).trans_eq (by simp))

theorem directed_43 (β B Δ : ℕ)
    (unique : ∀ s t, Reachable G s t → ∃ p : DWalk s t, UniqueShortest G w p)
    (J : Finset (V × V)) (hJ : J ⊆ candidates G)
    (bound : ∀ s t, Reachable G s t → cost G w J (s,t) ≤ B)
    (best : ∀ e ∈ candidates G, potential G w β ∅ - potential G w β {e} ≤ Δ) :
    potential G w β ∅ ≤ (active G w β).card * B + J.card * Δ :=
  threshold G w β B Δ unique id id (fun _ _ => Iff.rfl)
    (fun _ _ he => congrArg (fun x : V × V => s(x.1,x.2)) he) J hJ bound
    (fun e he => best e (hJ he))

theorem unordered_43 (β B Δ : ℕ) (hG : ∀ ⦃s t⦄, G s t → G t s)
    (unique : ∀ s t, Reachable G s t → ∃ p : DWalk s t, UniqueShortest G w p)
    (J : Finset (Sym2 V)) (hJ : J ⊆ Undirected.candidates G)
    (bound : ∀ s t, Reachable G s t → cost G w (Undirected.arcs J) (s,t) ≤ B)
    (best : ∀ e ∈ Undirected.candidates G,
      Undirected.potential G w β ∅ - Undirected.potential G w β {e} ≤ Δ) :
    Undirected.potential G w β ∅ ≤ (active G w β).card * B + J.card * Δ := by
  simp only [Undirected.potential,Undirected.arcs_empty] at best ⊢
  exact threshold G w β B Δ unique Undirected.arcs (fun x => s(x.1,x.2))
    (fun A x => Undirected.mem_arcs A _ _) (fun _ _ h => h) J
    (Undirected.arcs_subset_candidates G hG hJ) bound (fun e he => best e (hJ he))
end GreedyShortcuts.Completion
