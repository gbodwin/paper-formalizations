import SharpSeed
import Trim
namespace LightEFTSpanners.NativeWeighted.Layers.Exact
open Finset Raw Raw.Binary CorrectedRuntime
open scoped NNReal
variable {n m N q b f : ℕ} {p : Ports n m N} {G : Graph (Fin n) (Fin m)}
variable {w : Fin m → ℝ≥0} {A H B : Ids m} {d : Rows n m} {T : Fin (q+1) → Ids m}

open SimpleGraph Ports StoredForestHosts LightSpanners
attribute [local instance] Classical.propDecidable
def Connects (G : Graph (Fin n) (Fin m)) (A : Ids m) (q : ℕ) (T : Fin (q+1) → Ids m) :=
  ∀ u v : G.vertexSet, (∀ F : Ids m, F.card ≤ q → Nonempty (Walk G A F u v)) →
    ∀ i, NativeReach G (T i) u v

theorem full_pack {xs : List (Row N)} (hv : Valid xs) {Z : Finset (Key N)}
    (hz : edgeGraph Z ≤ graph xs) {x y : Fin N}
    (hr : (edgeGraph Z).IsEdgeReachable (q+1) x y) (i : Fin (q+1)) :
    (family (Pack.produce xs Z q) i).Reachable x y := by
  have hh := Raw.restrict_graph hv hz
  let ks := (Raw.restrictRows xs Z).map Row.key
  have he : edgeGraph ks.toFinset = edgeGraph Z := hh
  rw [← he] at hr
  unfold Pack.produce Pack.build
  rw [Pack.render_graph]
  have ha := Pack.allocate_spec (Nat.succ_pos q) (Pack.copies_even ks)
  exact Pack.project_joins (ha.sub i) (ha.keep x y (Pack.double_robust ks hr) i)

set_option maxHeartbeats 1300000 in
theorem all_components {xs : List (Row N)} (hv : Valid xs)
    (h : Layout p G A q) (hg : graph xs = p.up A) (hn : q+2 < N) :
    Connects G A q (p.prepare A xs q).2.1 := by
  obtain ⟨_,_,hc,_⟩ := assembled_polynomial SeedMatrix.Meter.polynomial_seed
  obtain ⟨hz,hpack,_,_⟩ := hc N xs hv q hn
  let Z := ((actual N).seed xs q).1.1
  let ys := ((actual N).pack xs Z q).1
  let Q := edgeGraph Z
  have hsub : Q ≤ graph xs := hz.2.1.1
  have hQ : IsFTConnectivityPreserver (p.up A) Q q := hg ▸ hz.2.1
  intro u v hr i
  obtain ⟨a,ha⟩ := h.many u.val
  obtain ⟨b,hb⟩ := h.many v.val
  have hreach : Q.IsEdgeReachable (q+1) (a 0) (b 0) := by
    intro s hs
    rw [Set.encard_eq_coe_toFinset_card] at hs
    have hf : s.toFinset.card ≤ q := Nat.le_of_lt_succ (by exact_mod_cast hs)
    have hd : (p.down A s.toFinset).card ≤ q := by
      apply le_trans _ hf
      apply card_le_card_of_injOn p.key
      · exact fun _ he => (mem_filter.mp he).2
      · exact h.inj.mono (show (p.down A s.toFinset : Set (Fin m)) ⊆ A from filter_subset _ _)
    obtain ⟨r⟩ := hr _ hd
    simpa only [afterFaults,Set.coe_toFinset] using
      (hQ.2 _ hf _ _).mp (lift_walk h Subset.rfl hf r (a 0) (b 0) (ha 0) (hb 0))
  have heq : ys = Pack.produce xs Z q :=
    (Pack.Meter.packed_spec xs Z (show q+1 ≤ N by omega)).1
  have hs : family ys i ≤ Q := (hpack.forest i).1
  have hr' : (family ys i).Reachable (a 0) (b 0) := by
    rw [heq]
    exact full_pack hv hsub hreach i
  have hp := projected h (hs.trans hQ.1) hr'
  rw [show (⟨_,h.all (p.home (a 0))⟩:G.vertexSet) = u from Subtype.ext (ha 0),
      show (⟨_,h.all (p.home (b 0))⟩:G.vertexSet) = v from Subtype.ext (hb 0)] at hp
  have he : p.bank A ys i = p.down A (family ys i).edgeFinset := by
    ext e
    rw [bank,down,down,mem_filter,mem_filter,mem_edgeFinset]
    simp only [family,ExecutableVoting.graph,LightSpanners.mem_edgeGraph]
    exact and_congr_right fun he => (and_iff_left (outside h he)).symm
  rw [← he] at hp
  exact hp

end LightEFTSpanners.NativeWeighted.Layers.Exact
