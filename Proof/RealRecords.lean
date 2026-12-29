import LightEFTSpanners.CorrectedRawGraph
import Mathlib.Tactic

namespace LightEFTSpanners.Raw.Binary
open SimpleGraph LightSpanners Finset
variable {n : ℕ}
attribute [local instance] Classical.propDecidable

def Encodes (xs : List (Row n)) (G : SimpleGraph (Fin n)) (w : Key n → ℝ) (a : ℝ) : Prop :=
  Valid xs ∧ graph xs = G ∧ ∀ e ∈ G.edgeSet, w e ≤ realWeight xs e ∧ realWeight xs e ≤ a*w e

theorem record_exists (G : SimpleGraph (Fin n)) (w : Key n → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) {a : ℝ} (ha : 1 < a) :
    ∃ xs, Encodes xs G w a := by
  classical
  have repr (e : Key n) : ∃ p : Fin n × Fin n, s(p.1,p.2) = e := by
    rcases e with ⟨x,y⟩
    exact ⟨(x,y),rfl⟩
  choose p hp using repr
  have rat (e : Key n) : ∃ b : ℚ, e ∈ G.edgeSet → w e < b ∧ (b:ℝ) < a*w e := by
    by_cases he : e ∈ G.edgeSet
    · obtain ⟨b,hb⟩ := exists_rat_btwn (show w e < a*w e by nlinarith [hw e he])
      exact ⟨b,fun _ => hb⟩
    · exact ⟨1,fun h => (he h).elim⟩
  choose b hb using rat
  let enc := Fintype.equivFin (Key n)
  let row : Key n → Row n := fun e => ⟨(enc e).val,(p e).1,(p e).2,b e⟩
  let xs := G.edgeFinset.toList.map row
  have hk : Row.key ∘ row = id := funext hp
  have hmap : xs.map Row.key = G.edgeFinset.toList := by simp [xs,List.map_map,hk]
  have hv : Valid xs := by
    refine ⟨?_,by rw [hmap]; exact nodup_toList _,?_⟩
    · rw [show xs = G.edgeFinset.toList.map row from rfl,List.map_map]
      exact (nodup_toList _).map (fun _ _ h => enc.injective (Fin.ext h))
    · intro r hr
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
      have hm : e ∈ G.edgeSet := mem_edgeFinset.mp (mem_toList.mp he)
      have hl : G.Adj (p e).1 (p e).2 := (mem_edgeSet _).mp (by rw [hp]; exact hm)
      exact ⟨hl.ne,show 0 < b e by exact_mod_cast (hw e hm).trans (hb e hm).1⟩
  refine ⟨xs,hv,?_,?_⟩
  · ext x y
    rw [← mem_edgeSet,graph_mem hv,hmap,mem_toList,mem_edgeFinset,mem_edgeSet]
  · intro e he
    have hmem : row e ∈ xs := List.mem_map.mpr ⟨e,mem_toList.mpr (mem_edgeFinset.mpr he),rfl⟩
    have hwt : weight xs e = b e := by
      have h := weight_at hv.2.1 hmem
      rw [show (row e).key = e from hp e] at h
      exact h
    rw [realWeight,hwt]
    exact ⟨(hb e he).1.le,(hb e he).2.le⟩

end LightEFTSpanners.Raw.Binary
