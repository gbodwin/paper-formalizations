import GreedyShortcuts.ChainLiveLateEntry
import GreedyShortcuts.ChainLateEntryDepth

/-! Depth of unsaturated late entries is monotone along the original greedy
history. Bounded depth gives a cubic drop in the unrestricted objective. -/
namespace GreedyShortcuts.ChainDistance.Context

open Finset DirectedPaths CanonicalSegments
open LinearDistancePreservers.ConsistentTiebreaking
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

theorem liveLateEntry_acyclic (H : Finset (V × V)) (s : V) :
    Acyclic (T.LiveLateEntry H s) := by
  apply (acyclic_iff_reachable_antisymm _).mpr
  intro a b hab hba
  have lift {u v : V} (h : Reachable (T.LiveLateEntry H s) u v) : Reachable (T.LateEntry s) u v := by
    obtain ⟨p,hp⟩ := h
    exact reachable_of_lift (fun _ _ h => reachable_edge (T.lateEntry_of_live h)) p hp
  exact (acyclic_iff_reachable_antisymm _).mp (T.lateEntry_acyclic s) a b (lift hab) (lift hba)

noncomputable def liveLateEntryDepth (H : Finset (V × V)) (s t : V) : ℕ :=
  endingDepth (T.LiveLateEntry H s) t

theorem liveLateEntryDepth_antitone (s t : V) : Antitone (fun H => T.liveLateEntryDepth H s t) := by
  intro H J hHJ
  exact endingDepth_mono (T.liveLateEntry_acyclic J s) (T.liveLateEntry_acyclic H s)
    (fun _ _ => T.liveLateEntry_antitone hHJ) t

theorem liveLateEntryDepth_le_static (H : Finset (V × V)) (s t : V) :
    T.liveLateEntryDepth H s t ≤ T.lateEntryDepth s t :=
  endingDepth_mono (T.liveLateEntry_acyclic H s) (T.lateEntry_acyclic s)
    (fun _ _ => T.lateEntry_of_live) t

theorem liveLateEntryDepth_lt {H : Finset (V × V)} {s z t : V} (h : T.LiveLateEntry H s z t) :
    T.liveLateEntryDepth H s z < T.liveLateEntryDepth H s t :=
  endingDepth_lt (T.liveLateEntry_acyclic H s) (T.lateEntry_ne (T.lateEntry_of_live h)) h

theorem importantBadEndWindow_live_entry {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t : V} {k : ℕ} (hlarge : 6*k ≤ T.distance H s t) (hbad : T.ImportantBadEndWindow H s t k) :
    ∃ z, T.LiveLateEntry H s z t ∧ T.distance H s t ≤ T.distance H s z + 5*k := by
  obtain ⟨u,v,p,q,r,hsv,hall,_,hp,hlate,hcheap⟩ := hbad
  have hpq := (allowed_append _ _ _).mp hall
  have hparts := (allowed_append _ _ _).mp hpq.1
  have reach {a b : V} (w : DWalk a b) (hw : Allowed (T.graph H s) w) : Reachable T.G a b :=
    (reachable_augment_iff T.G _ (T.augmentation_legal hH) _ _).mp
      ⟨w,allowed_mono (fun _ _ h => h.1) hw⟩
  have hsu := reach p hparts.1
  have hpu := T.distance_le_walk H hsu p hparts.1
  rcases T.distance_guard_dichotomy_unsaturated hH hsu (reach q hparts.2) hsv with
      htriangle | ⟨z,a,b,hz,hw,ha,_,hd⟩
  · omega
  · exact ⟨z,⟨hz,a,b,v,hw,hsv,ha,reach r hpq.2⟩,by omega⟩

theorem exists_window_drop_of_live_depth {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t : V} (hst : (s,t) ∈ T.important) (L A k : ℕ) (hk : 0 < k)
    (hscale : 16*(A+1)*k ≤ L) (hdist : L ≤ T.distance H s t)
    (hdepth : T.liveLateEntryDepth H s t ≤ A) :
    ∃ e ∈ candidates T.G, 2*k^3 ≤ T.potential H - T.potential (insert e H) := by
  obtain ⟨z,hz,_,hlong,hgood⟩ := T.exists_stable_target_by_rank hst L A k hk hscale hdist
    (T.liveLateEntryDepth H s) (fun v => T.ImportantBadEndWindow H s v k) hdepth (by
      intro v hlarge hbad
      obtain ⟨y,hy,hloss⟩ := T.importantBadEndWindow_live_entry hH hlarge hbad
      exact ⟨y,hy.1,T.lateEntry_reachable (T.lateEntry_of_live hy),T.liveLateEntryDepth_lt hy,hloss⟩)
  obtain ⟨p,hp,hmin⟩ := T.distance_spec H (T.important_spec hz).1
  have hs : 16*k ≤ L := by nlinarith
  exact T.stable_important_path_rectangle hH p hp hmin k hk (by omega) hgood

theorem exists_cubic_drop_of_live_depth {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t : V} (hst : (s,t) ∈ T.important) (L A : ℕ) (hL : 3 ≤ L)
    (hdist : L ≤ T.distance H s t) (hdepth : T.liveLateEntryDepth H s t ≤ A) :
    ∃ e ∈ candidates T.G, L^3 ≤ 16384*(A+1)^3*(T.potential H - T.potential (insert e H)) :=
  T.exists_cubic_drop_of_window hst L A hL hdist
    (fun k hk hscale => T.exists_window_drop_of_live_depth hH hst L A k hk hscale hdist hdepth)

end GreedyShortcuts.ChainDistance.Context
