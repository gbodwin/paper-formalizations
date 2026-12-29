import GreedyShortcuts.ChainRankAvoidanceBudget
import GreedyShortcuts.ChainCommonSuffixGain

/-! A common reachable ancestor cut supplies cubic gain even when the cut
is wide. The earlier pivot can lie outside every minimum to the target. -/

namespace GreedyShortcuts.ChainDistance.Context

open Finset SimpleGraph DirectedPaths ChainFirst CanonicalSegments ShortcutWalk
open LinearDistancePreservers.ConsistentTiebreaking

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

private theorem mem_cut_of_rank {H : Finset (V × V)} {s t u : V} {r : ℕ}
    (hu : (s,u) ∈ T.important) (hut : Reachable T.G u t) (hrank : T.distance H s u = r) :
    u ∈ T.rootRankCut H s t r := by
  classical
  exact Finset.mem_filter.mpr ⟨T.mem_rootHeadCone_iff.mpr ⟨hu,hut,T.important_covered hu⟩,hrank⟩

/-- The last k important entries on a root minimum give distinct nearby
source rows at the pivot in their own filters. -/
theorem nearby_pivot_rows {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s a : V} (hsa : Reachable T.G s a) (k : ℕ) (hk : k ≤ T.distance H s a) :
    ∃ rows : Finset V, rows.card = k ∧ ∀ u ∈ rows,
      Reachable T.G s u ∧ Reachable T.G u a ∧
      T.distance H s u ≤ T.distance H s a ∧ T.distance H u a ≤ k := by
  classical
  obtain ⟨q,hq,hmin⟩ := T.distance_spec H hsa
  let A := T.distance H s a
  have hlevels (j : Fin k) : ∃ l, l ≤ q.length ∧ T.count (q.take l) = A-k+j.val+1 ∧
      (s,q.getVert l) ∈ T.important := by
    have hL := j.isLt
    exact T.exists_entry_level hH q hq _ (by omega) (by dsimp only [A]; omega)
  choose f hf using hlevels
  let row (j : Fin k) := q.getVert (f j)
  have rank (j : Fin k) : T.distance H s (row j) = A-k+j.val+1 :=
    (T.minimum_take hH q hq hmin (f j)).symm.trans (hf j).2.1
  have hinj : Function.Injective row := by
    intro j l he
    have h := congrArg (T.distance H s) he
    rw [rank,rank] at h
    exact Fin.ext (by omega)
  refine ⟨Finset.univ.image row,by simp [Finset.card_image_of_injective _ hinj],?_⟩
  intro u hu
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
  have hsu := (T.important_spec (hf j).2.2).1
  have hseg := reachable_segment (allowed_mono (fun _ _ h => h.1) hq) (hf j).1
  rw [Walk.getVert_length] at hseg
  have hua : Reachable T.G (row j) a :=
    (reachable_augment_iff T.G _ (T.augmentation_legal hH) _ _).mp hseg
  have hqd := allowed_subwalk hq (q.isSubwalk_drop (f j))
  have hd := T.distance_le_walk H hua (q.drop (f j)) (T.allowed_rebase hH hsu _ hqd)
  obtain ⟨c,hc⟩ := T.important_covered (hf j).2.2
  have hCount := T.count_append_exact hH (q.take (f j)) (q.drop (f j))
    (by simpa only [Walk.append_take_drop_eq] using hq)
  rw [Walk.append_take_drop_eq,hc,Option.toFinset_some,Finset.card_singleton,
    (hf j).2.1,hmin] at hCount
  have hj := j.isLt
  refine ⟨hsu,hua,?_,?_⟩
  · rw [rank]
    omega
  · omega

/-- A pivot need only reach entries with an admitted suffix to the target. -/
theorem gain_of_reaching_admitted_rank_cut {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s a t : V} (hsa : Reachable T.G s a) (hst : (s,t) ∈ T.important)
    (k R : ℕ) (hk : 0 < k) (hR : k ≤ R) (ha : k ≤ T.distance H s a)
    (hBefore : T.distance H s a+R < T.distance H s t)
    (hcut : ∀ z, (s,z) ∈ T.important → T.distance H s z = T.distance H s t-R →
      Reachable (T.graph H s) z t → Reachable T.G a z) :
    ∃ e ∈ candidates T.G, k^2*(R+1-2*k) ≤ T.potential H - T.potential (insert e H) := by
  classical
  obtain ⟨p,hp,hmin⟩ := T.distance_spec H (T.important_spec hst).1
  let r := T.distance H s t-R
  obtain ⟨i,hi,hir,hip⟩ := T.exists_entry_level hH p hp r (by dsimp [r]; omega)
    (by dsimp [r]; omega)
  have hai := hcut _ hip ((T.minimum_take hH p hp hmin i).symm.trans hir)
    ⟨p.drop i,allowed_subwalk hp (p.isSubwalk_drop i)⟩
  obtain ⟨rows,hCard,hRows⟩ := T.nearby_pivot_rows hH hsa k ha
  have long (u : V) (hu : u ∈ rows) : R < T.distance H u t := by
    obtain ⟨hsu,hua,hrank,_⟩ := hRows u hu
    by_contra! hs
    obtain ⟨z,hz,hr,hzt,hno⟩ := T.rank_cut_admitted_avoidance hH hsu hst R (by omega) (fun _ => hs)
    exact hno (reachable_trans hua (hcut _ hz hr hzt))
  obtain ⟨b,heb,hgain⟩ := T.shared_suffix_margin hH p hp hmin i hai k hk
    (by dsimp only [r] at hir; omega) rows (fun u hu => ⟨(hRows u hu).1,(hRows u hu).2.1⟩)
  have hsum : k*(R+1-2*k) ≤ ∑ u ∈ rows,(T.distance H u t-T.distance H u a-k) := calc
    _ = ∑ _ ∈ rows,(R+1-2*k) := by simp [hCard]
    _ ≤ _ := Finset.sum_le_sum (fun u hu => by
      have h₁ := (hRows u hu).2.2.2
      have h₂ := long u hu
      omega)
  have hh := Nat.mul_le_mul_left k hsum
  rw [show k*(k*(R+1-2*k)) = k^2*(R+1-2*k) by ring] at hh
  exact ⟨(a,b),heb,hh.trans hgain⟩

theorem exists_admitted_ancestor_avoiding_of_small_gain {H : Finset (V × V)}
    (hH : H ⊆ candidates T.G) {s u v : V} (hsu : Reachable T.G s u) (hv : (s,v) ∈ T.important)
    (k : ℕ) (hk : 0 < k) (hku : k ≤ T.distance H s u)
    (hGap : T.distance H s u + 3*k < T.distance H s v)
    (hsmall : ∀ e ∈ candidates T.G, T.potential H - T.potential (insert e H) < k^3) :
    ∃ p, (s,p) ∈ T.important ∧ T.distance H s p = T.distance H s v - 3*k ∧
      Reachable (T.graph H s) p v ∧ ¬ Reachable T.G u p := by
  by_contra! hAll
  obtain ⟨e,he,hGain⟩ := T.gain_of_reaching_admitted_rank_cut hH hsu hv k (3*k) hk
    (by omega) hku hGap hAll
  have hCub : k^3 ≤ k^2*(3*k+1-2*k) := by
    rw [show k^3 = k^2*k by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  exact (hsmall e he).not_ge (hCub.trans hGain)

/-- A pivot reaching the entire high cut pays using its last k old
prefix rows. Its root rank can be arbitrarily far from the original source. -/
theorem gain_of_reaching_rank_cut {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s a t : V} (hsa : Reachable T.G s a) (hst : (s,t) ∈ T.important)
    (k R : ℕ) (hk : 0 < k) (hR : k ≤ R) (ha : k ≤ T.distance H s a)
    (hBefore : T.distance H s a+R < T.distance H s t)
    (hcut : ∀ z ∈ T.rootRankCut H s t (T.distance H s t-R), Reachable T.G a z) :
    ∃ e ∈ candidates T.G, k^2*(R+1-2*k) ≤ T.potential H - T.potential (insert e H) := by
  apply T.gain_of_reaching_admitted_rank_cut hH hsa hst k R hk hR ha hBefore
  intro z hz hr hAdmit
  obtain ⟨q,hq⟩ := hAdmit
  exact hcut z (T.mem_cut_of_rank hz (T.reachable_from_walk_start hH q hq q.end_mem_support) hr)


theorem missed_rank_cut_of_small_gain {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s a t : V} (hsa : Reachable T.G s a) (hst : (s,t) ∈ T.important)
    (k R : ℕ) (hk : 0 < k) (hR : k ≤ R) (ha : k ≤ T.distance H s a)
    (hBefore : T.distance H s a+R < T.distance H s t)
    (hsmall : ∀ e ∈ candidates T.G, T.potential H - T.potential (insert e H) < k^2*(R+1-2*k)) :
    ∃ z ∈ T.rootRankCut H s t (T.distance H s t-R), ¬ Reachable T.G a z := by
  by_contra! hall
  obtain ⟨e,he,hgain⟩ := T.gain_of_reaching_rank_cut hH hsa hst k R hk hR ha hBefore hall
  exact (hsmall e he).not_ge hgain

theorem cubic_gain_of_reaching_cut {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s a t : V} (hsa : Reachable T.G s a) (hst : (s,t) ∈ T.important)
    (k : ℕ) (hk : 0 < k) (hlarge : 8*k ≤ T.distance H s t)
    (ha₁ : k ≤ T.distance H s a) (ha₂ : T.distance H s a ≤ 2*k)
    (hcut : ∀ z ∈ T.rootRankCut H s t (T.distance H s t-5*k), Reachable T.G a z) :
    ∃ e ∈ candidates T.G, 2*k^3 ≤ T.potential H - T.potential (insert e H) := by
  obtain ⟨e,he,hgain⟩ := T.gain_of_reaching_rank_cut hH hsa hst k (5*k) hk
    (by omega) ha₁ (by omega) hcut
  refine ⟨e,he,?_⟩
  calc
    2*k^3 = k^2*(2*k) := by ring
    _ ≤ k^2*(5*k+1-2*k) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := hgain

/-- With a small raw cap every eligible early pivot misses some entry
at the specified late rank, irrespective of the late cut's width. -/
theorem missing_high_rank_of_small_gain {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s a t : V} (hsa : Reachable T.G s a) (hst : (s,t) ∈ T.important)
    (k : ℕ) (hk : 0 < k) (hlarge : 8*k ≤ T.distance H s t)
    (ha₁ : k ≤ T.distance H s a) (ha₂ : T.distance H s a ≤ 2*k)
    (hsmall : ∀ e ∈ candidates T.G, T.potential H - T.potential (insert e H) < 2*k^3) :
    ∃ z ∈ T.rootRankCut H s t (T.distance H s t-5*k), ¬ Reachable T.G a z := by
  by_contra! hcut
  obtain ⟨e,he,hgain⟩ := T.cubic_gain_of_reaching_cut hH hsa hst k hk hlarge ha₁ ha₂ hcut
  exact (hsmall e he).not_ge hgain

end GreedyShortcuts.ChainDistance.Context
