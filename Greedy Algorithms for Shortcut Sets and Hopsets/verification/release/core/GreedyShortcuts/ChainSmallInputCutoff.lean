import GreedyShortcuts.ChainCutoffFeasibility
import GreedyShortcuts.ChainCover

/-! A fully covered three-vertex fork violates the literal cutoff-one
stopping test. Empty shortcuts already give a constant hopbound on every
input below the first cube with integer cutoff two. -/
namespace GreedyShortcuts.ChainSmallInputCutoff

open Finset SimpleGraph DirectedPaths CanonicalSegments ChainFirst ChainUnion ChainCover
open LinearDistancePreservers.ConsistentTiebreaking

def fork (u v : Fin 3) : Prop :=
  u = 0 ∧ (v = 1 ∨ v = 2)

private theorem reaches_from_leaf {u v : Fin 3} (hu : u ≠ 0) :
    Reachable fork u v → u = v := by
  rintro ⟨p,hp⟩
  cases p with
  | nil => rfl
  | cons a p => exact (hu ((allowed_cons _ a p).mp hp).1.1).elim

private theorem fork_acyclic : Acyclic fork := by
  apply (acyclic_iff_reachable_antisymm _).mpr
  intro u v huv hvu
  by_cases hu : u = 0
  · by_cases hv : v = 0
    · exact hu.trans hv.symm
    · exact (reaches_from_leaf hv hvu).symm
  · exact reaches_from_leaf hu huv

private def singleton (c : Fin 3) : Chain fork where
  length := 1
  node := fun _ => c
  injective := by
    intro i j _
    exact Subsingleton.elim i j
  forward i j hij := by omega

private theorem singleton_support (c : Fin 3) : (singleton c).support = {c} := by
  ext x
  constructor
  · intro hx
    obtain ⟨_,_,he⟩ := Finset.mem_image.mp hx
    exact Finset.mem_singleton.mpr he.symm
  · intro hx
    exact Finset.mem_image.mpr ⟨(0 : Fin 1),Finset.mem_univ _,(Finset.mem_singleton.mp hx).symm⟩

private theorem singleton_disjoint :
    Pairwise (fun c d => Disjoint (singleton c).support (singleton d).support) := by
  intro c d hne
  simp [singleton_support,hne]

/-- There is a legal fully covering option at the printed chain count,
so maximizing coverage on this input entails covering all three vertices. -/
theorem fork_full_cover_exists :
    ∃ T : ChainDistance.Context (Fin 3) (Fin 3),
      T.G = fork ∧ IsCover T 0 ∧ ∀ v, label T.chains v ≠ none := by
  let T : ChainDistance.Context (Fin 3) (Fin 3) :=
    { G := fork
      acyclic := fork_acyclic
      chains := singleton
      disjoint := singleton_disjoint
      K := 1
      witnesses := fun c => Classical.choice (pathWitness_nonempty _ _ (by rfl : (singleton c).length ≤ 1)) }
  have hf (v : Fin 3) : label T.chains v = some v :=
    label_of_mem T.chains T.disjoint (by simp [T,singleton_support])
  exact ⟨T,rfl,fun _ _ p _ _ => by simp [uncovered,hf],fun v => by simp [hf v]⟩

/-- Both leaves cannot share a chain. Every fully covering choice
therefore has a reachable cross-chain demand with endpoint floor two. -/
theorem fork_full_cover_unattainable {I : Type*} [Fintype I] [DecidableEq I]
    (T : ChainDistance.Context (Fin 3) I)
    (hG : T.G = fork) (hfull : ∀ v, label T.chains v ≠ none) :
    ∀ H, ¬ T.stopped 1 H := by
  obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp (hfull 0)
  obtain ⟨c₁,h₁⟩ := Option.ne_none_iff_exists'.mp (hfull 1)
  obtain ⟨c₂,h₂⟩ := Option.ne_none_iff_exists'.mp (hfull 2)
  have hne : c₁ ≠ c₂ := by
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (mem_of_label T.chains h₁)
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (mem_of_label T.chains (h.symm ▸ h₂))
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hr : Reachable fork 1 2 := by
        rw [← hG,← hi,← hj]
        exact (T.chains c₁).forward _ _ hlt
      exact (by decide : (1 : Fin 3) ≠ 2) (reaches_from_leaf (by decide) hr)
    · exact (by decide : (1 : Fin 3) ≠ 2) (hi.symm.trans hj)
    · have hr : Reachable fork 2 1 := by
        rw [← hG,← hi,← hj]
        exact (T.chains c₁).forward _ _ hgt
      exact (by decide : (2 : Fin 3) ≠ 1) (reaches_from_leaf (by decide) hr)
  by_cases h : c = c₁
  · have hr : Reachable T.G 0 2 := hG.symm ▸ reachable_edge ⟨rfl,Or.inr rfl⟩
    exact T.no_cutoff_one_of_cross_chain hr hc h₂ (h.symm ▸ hne)
  · have hr : Reachable T.G 0 1 := hG.symm ▸ reachable_edge ⟨rfl,Or.inl rfl⟩
    exact T.no_cutoff_one_of_cross_chain hr hc h₁ h

/-- The finite-input correction returns the empty set of shortcuts. -/
theorem empty_shortcuts_small_hop {V : Type*} [Fintype V] [DecidableEq V]
    (G : V → V → Prop) (hn : Fintype.card V < 8) {s t : V}
    (hr : Reachable G s t) :
    ∃ p : DWalk s t, Allowed (augment G ∅) p ∧ p.length ≤ 6 := by
  let p := canonical G s t hr
  have hp := canonical_optimal G s t hr
  have hlen : p.support.toFinset.card = p.length+1 := by
    rw [List.toFinset_card_of_nodup hp.2.1.support_nodup,Walk.length_support]
  have hcard := Finset.card_le_univ p.support.toFinset
  have hallowed : Allowed (augment G ∅) p :=
    allowed_mono (fun _ _ h => Or.inl h) hp.1
  exact ⟨p,hallowed,by omega⟩

end GreedyShortcuts.ChainSmallInputCutoff
