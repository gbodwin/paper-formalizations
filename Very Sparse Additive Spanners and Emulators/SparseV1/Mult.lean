import SparseV1.Moore
import Mathlib.Data.Nat.Log

namespace SparseV1
open SimpleGraph Finset SlackSparsification VFTSpanners
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]

def scale (n : ℕ) := Nat.log 2 n + 1

theorem small_mult (G : SimpleGraph V) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.edgeFinset.card ≤ 4 * Fintype.card V ∧
      ∀ x y, G.Adj x y → H.edist x y ≤ ↑(2 * scale (Fintype.card V)) := by
  let n := Fintype.card V
  let r := scale n
  have hr : 1 ≤ r := Nat.le_add_left _ _
  let S := G.edgeFinset.powerset.filter fun E => HighGirth (graphOfEdges E) (2*r)
  have hS : S.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
    intro a p hp
    cases p with
    | nil => exact (hp.ne_nil rfl).elim
    | cons h p => exact (notMem_empty _ h.1).elim
  obtain ⟨E,hE,hmax⟩ := exists_max_image S card hS
  obtain ⟨hsub,hg⟩ := mem_filter.mp hE
  let H := graphOfEdges E
  refine ⟨H,graphOfEdges_le (mem_powerset.mp hsub), ?_, ?_⟩
  · have hpow := moore_edge_bound H r hr hg
    have hn : n ≤ 2^r := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
    apply (Nat.pow_le_pow_iff_left (by omega : r ≠ 0)).mp
    calc
      _ ≤ 2^r * n^(r+1) := hpow
      _ = 2^r * n^r * n := by rw [pow_succ,mul_assoc]
      _ ≤ 2^r * n^r * 2^r := Nat.mul_le_mul_left _ hn
      _ = (4 * n)^r := by rw [show 4 = 2*2 by decide, mul_pow, mul_pow]; ac_rfl
  intro x y hxy
  by_contra bad
  let e := s(x,y)
  have hne : e ∉ E := by
    intro he
    have hx : H.Adj x y := ⟨he,hxy.ne⟩
    apply bad
    rw [edist_eq_one_iff_adj.mpr hx]
    exact_mod_cast (show 1 ≤ 2*r by omega)
  have hi : insert e E ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (by simpa [e] using hxy)
      (mem_powerset.mp hsub)), ?_⟩
    intro a p hp
    by_contra! hlen
    have old : ∀ d ∈ p.edges, d ≠ e → d ∈ H.edgeSet := by
      intro d hd hde
      have hh : d ∈ (↑(insert e E) : Set (Sym2 V)) \ Sym2.diagSet := by
        simpa [graphOfEdges] using p.edges_subset_edgeSet hd
      show d ∈ (graphOfEdges E).edgeSet
      simp only [graphOfEdges,edgeSet_fromEdgeSet]
      exact ⟨(mem_insert.mp hh.1).resolve_left hde, hh.2⟩
    by_cases hep : e ∈ p.edges
    · obtain ⟨u,v,huv,q,hq,ho,_⟩ := cycle_complement p hp hep
      have hold := fun d hd => old d (ho d hd).1 (ho d hd).2
      have he := (q.transfer H hold).edist_le
      rw [Walk.length_transfer] at he
      have hle : H.edist v u ≤ ↑(2*r) :=
        he.trans (by exact_mod_cast (show q.length ≤ 2*r by omega))
      rcases Sym2.eq_iff.mp huv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact bad (by rw [edist_comm]; exact hle)
      · exact bad hle
    · have hold := fun d hd => old d hd (fun eq => hep (eq ▸ hd))
      exact (hg a (p.transfer H hold) (hp.transfer hold)).not_ge (by rw [Walk.length_transfer]; exact hlen)
  have h := hmax _ hi
  rw [card_insert_of_notMem hne] at h
  omega

end SparseV1
