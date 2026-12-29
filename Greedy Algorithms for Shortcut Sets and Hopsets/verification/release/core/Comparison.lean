import WarmupAll
namespace GreedyShortcuts.Completion
open Finset DirectedPaths WeightedPaths SimpleGraph
open GraphGreedy (contribution contribution_mono contribution_le)
open scoped NNReal
variable {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
variable (G : V → V → Prop) (w : V → V → ℝ≥0)

noncomputable def cost (A : Finset (V × V)) (d : V × V) :=
  hopDistance (augment G A) (augmentWeight G w A) d.1 d.2

/-- Restrict to comparison darts actually used by the minimum. Their
unordered edges are distinct, even when the data structure has both arcs. -/
theorem distinct_savings (bundle : Finset α → Finset (V × V)) (key : V × V → α)
    (mem : ∀ J e, e ∈ bundle J ↔ key e ∈ J)
    (same : ∀ a b, key a = key b → s(a.1,a.2) = s(b.1,b.2))
    (J : Finset α) (hJ : bundle J ⊆ candidates G)
    (d : V × V) (p : DWalk d.1 d.2) (hp : UniqueShortest G w p) :
    hopDistance G w d.1 d.2 ≤ cost G w (bundle J) d +
      ∑ e ∈ J, (hopDistance G w d.1 d.2 - cost G w (bundle {e}) d) := by
  classical
  let A := bundle J
  have hr : Reachable G d.1 d.2 := ⟨p,hp.1.1⟩
  have ha := reachable_augment G A hr
  let q := minHopPath (augment G A) (augmentWeight G w A) d.1 d.2 ha
  have hq := minHopPath_spec (augment G A) (augmentWeight G w A) d.1 d.2 ha
  let U := A.filter fun e => ∃ a ∈ q.darts, (a.fst,a.snd) = e
  have hu : U ⊆ A := filter_subset _ _
  have heq : expansionLength G w A q = expansionLength G w U q := by
    unfold expansionLength
    apply congrArg List.sum
    apply List.map_congr_left
    intro a h
    have iff : (a.fst,a.snd) ∈ U ↔ (a.fst,a.snd) ∈ A :=
      ⟨@hu _,fun he => mem_filter.mpr ⟨he,a,h,rfl⟩⟩
    simp only [iff]
  have hmin : MinHopShortest G w p := ⟨hp.1,fun z hz => by rw [hp.2 z hz]⟩
  have hl := hmin.length_eq_hopDistance
  obtain ⟨hex,hs⟩ := unique_expansion hJ hp hq.1
  let gain := fun a => hopDistance G w d.1 d.2 - cost G w (bundle {key a}) d
  have hh := expansionLength_le G w U gain q hq.isPath (by
    intro a hd he
    have he' := hu he
    have hc := (mem_candidates G _).mp (hJ he')
    have hx := hop_after_subwalk hp.1 (hs a hd he') hc.1
    have hh' := (minHopPath_spec G w a.fst a.snd hc.2).length_eq_hopDistance
    rw [hh',hl] at hx
    let e := (a.fst,a.snd)
    have hsub : bundle {key e} ⊆ bundle J := by
      intro b hb
      apply (mem _ _).mpr
      rw [mem_singleton.mp ((mem _ _).mp hb)]
      exact (mem _ _).mp he'
    have hm := hopDistance_augment_mono G w (singleton_subset_iff.mpr (hJ he'))
      (hsub.trans hJ) (singleton_subset_iff.mpr ((mem _ _).mpr (mem_singleton_self _))) hr
    change hopDistance G w a.fst a.snd ≤ 1 + (hopDistance G w d.1 d.2 -
      hopDistance (augment G (bundle {key e})) (augmentWeight G w (bundle {key e})) d.1 d.2)
    dsimp only [e] at *
    omega)
  have hsum : (∑ a ∈ U, gain a) ≤
      ∑ e ∈ J, (hopDistance G w d.1 d.2 - cost G w (bundle {e}) d) := by
    apply sum_le_sum_of_injOn key
    · intro a ha' b hb h
      obtain ⟨x,hx,rfl⟩ := (mem_filter.mp ha').2
      obtain ⟨y,hy,rfl⟩ := (mem_filter.mp hb).2
      have hn : q.edges.Nodup := Walk.edges_nodup_of_support_nodup hq.isPath.support_nodup
      rw [Walk.edges_eq_map_darts] at hn
      have : x = y := List.inj_on_of_nodup_map hn hx hy (same _ _ h)
      rw [this]
    · intro e he
      obtain ⟨a,ha',rfl⟩ := mem_image.mp he
      exact (mem _ _).mp (hu ha')
    · intro a _
      exact le_rfl
    · intro _ _ _
      exact Nat.zero_le _
  rw [← heq,← hex,hl,hq.length_eq_hopDistance] at hh
  exact hh.trans (Nat.add_le_add_left hsum _)
end GreedyShortcuts.Completion
