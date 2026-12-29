import Ports
namespace LightEFTSpanners.NativeWeighted.Layers
open Finset Raw Raw.Binary SimpleGraph
variable {N : ℕ}
def catalog (N : ℕ) :=
  (((List.finRange N).product (List.finRange N)).map (fun z => s(z.1,z.2))).dedup

def keysOf (K : SimpleGraph (Fin N)) [DecidableRel K.Adj] :=
  (catalog N).filter (fun k => decide (K.Adj (ends k).1 (ends k).2))

theorem keysOf_mem (K : SimpleGraph (Fin N)) [DecidableRel K.Adj] (k : Key N) :
    k ∈ keysOf K ↔ k ∈ K.edgeSet := by
  have h : k ∈ catalog N := by
    obtain ⟨x,y⟩ := k
    exact List.mem_dedup.mpr (List.mem_map.mpr ⟨(x,y),List.mem_product.mpr ⟨by simp,by simp⟩,rfl⟩)
  rw [keysOf,List.mem_filter,decide_eq_true_eq,← mem_edgeSet,ends_key,and_iff_right h]

def row (v : Key N → ℚ) (z : Key N × ℕ) : Row N :=
  ⟨z.2,(ends z.1).1,(ends z.1).2,v z.1⟩
def write (K : SimpleGraph (Fin N)) [DecidableRel K.Adj] (v : Key N → ℚ) :=
  (keysOf K).zipIdx.map (row v)

theorem write_spec (K : SimpleGraph (Fin N)) [DecidableRel K.Adj] (v : Key N → ℚ)
    (hp : ∀ k ∈ K.edgeSet, 0 < v k) :
    Valid (write K v) ∧ graph (write K v) = K ∧
      (∀ k ∈ K.edgeSet, realWeight (write K v) k = (v k:ℝ)) ∧ (write K v).length ≤ N*N := by
  have he (z : Key N × ℕ) : (row v z).key = z.1 := ends_key _
  have hm : (write K v).map Row.key = keysOf K := by
    rw [write,List.map_map,show Row.key ∘ row v = Prod.fst from funext he,List.zipIdx_map_fst]
  have hv : Valid (write K v) := by
    refine ⟨?_,?_,?_⟩
    · rw [write,List.map_map,show Row.id ∘ row v = Prod.snd by rfl,List.zipIdx_map_snd]
      exact List.nodup_range' _
    · rw [hm]
      exact (List.nodup_dedup _).filter _
    · intro x hx
      have hk := List.mem_map_of_mem (f:=Row.key) hx
      rw [hm,keysOf_mem] at hk
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
      rw [he] at hk
      exact ⟨((K.mem_edgeSet).mp (by unfold row;dsimp only;rw [ends_key];exact hk)).ne,hp _ hk⟩
  refine ⟨hv,?_,?_,?_⟩
  · ext x y
    rw [← mem_edgeSet,graph_mem hv,hm,keysOf_mem,mem_edgeSet]
  · intro k hk
    have hh : k ∈ (write K v).map Row.key := by rw [hm,keysOf_mem];exact hk
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hh
    rw [realWeight,weight_at hv.2.1 hx]
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    rw [he];rfl
  · rw [write,List.length_map,List.length_zipIdx]
    apply le_trans (List.length_filter_le _ _)
    apply le_trans ((List.dedup_sublist _).length_le)
    rw [List.length_map];exact (List.length_product (List.finRange N) (List.finRange N)).trans_le (by simp)

end LightEFTSpanners.NativeWeighted.Layers
