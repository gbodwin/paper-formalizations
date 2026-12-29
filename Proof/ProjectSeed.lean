import Sampler13
namespace LightEFTSpanners.NativeWeighted.Layers.Exact
open Finset Raw Raw.Binary CorrectedRuntime
open scoped NNReal
variable {n m N q b f : ℕ} {p : Ports n m N} {G : Graph (Fin n) (Fin m)}
variable {w : Fin m → ℝ≥0} {A H B : Ids m} {d : Rows n m} {T : Fin (q+1) → Ids m}

open LightSpanners SimpleGraph
attribute [local instance] Classical.propDecidable

theorem seed_preserves (h : Ports.Layout p G A q) {Q : SimpleGraph (Fin N)}
    (hp : IsFTConnectivityPreserver (p.up A) Q q) :
    IsConnectivityPreserver G A (p.down A Q.edgeFinset) q := by
  refine ⟨filter_subset _ _,?_⟩
  intro F hf u v r
  obtain ⟨s⟩ := r
  let Z := (F ∩ A).image p.key
  have hz : Z.card ≤ q := card_image_le.trans ((card_le_card inter_subset_left).trans hf)
  have hz' : p.down A Z ⊆ F := by
    intro e he
    obtain ⟨ha,hk⟩ := mem_filter.mp he
    obtain ⟨a,hm,heq⟩ := mem_image.mp hk
    rw [← h.inj (mem_inter.mp hm).2 ha heq]
    exact (mem_inter.mp hm).1
  obtain ⟨s',_⟩ := s.transfer_faults (fun _ => 0) (D:=p.down A Z) (fun _ _ hh hh' => hh (hz' hh'))
  obtain ⟨a,ha⟩ := h.many u.val
  obtain ⟨b,hb⟩ := h.many v.val
  have hreach := Ports.lift_walk h Subset.rfl hz s' (a 0) (b 0) (ha 0) (hb 0)
  have hsub : afterFaults Q Z ≤ Q := fun _ _ adj => (deleteEdges_adj.mp adj).1
  obtain ⟨r'⟩ := Ports.projected h (hsub.trans hp.1) ((hp.2 Z hz _ _).mp hreach)
  rw [show (⟨_,h.all (p.home (a 0))⟩:G.vertexSet) = u from Subtype.ext (ha 0),
      show (⟨_,h.all (p.home (b 0))⟩:G.vertexSet) = v from Subtype.ext (hb 0)] at r'
  obtain ⟨r'',_⟩ := r'.transfer_faults (fun _ => 0) (D:=F) (by
    intro e he _ heF
    obtain ⟨hm,hk⟩ := mem_filter.mp he
    have adj := (afterFaults Q Z).mem_edgeSet.mp (mem_edgeFinset.mp hk)
    exact (deleteEdges_adj.mp adj).2 (mem_image_of_mem p.key (mem_inter.mpr ⟨heF,hm⟩)))
  refine ⟨r''.mono ?_⟩
  intro e he
  obtain ⟨hm,hk⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨hm,mem_edgeFinset.mpr (edgeSet_mono hsub (mem_edgeFinset.mp hk))⟩

end LightEFTSpanners.NativeWeighted.Layers.Exact
