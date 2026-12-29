import FixedStretch.Meets
import FixedStretch.Queries
import Mathlib.Combinatorics.SimpleGraph.Metric

namespace Consumer
open SimpleGraph FixedStretch VFTSpanners
open scoped ENNReal ENat

variable {V : Type} {G : SimpleGraph V} {u v : V}

theorem unit_length (p : G.Walk u v) : walkWeight unitW p = (p.length : ℝ) := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [walkWeight_cons,unitW,ih,add_comm]

/-- Compare all finite thresholds to the extended graph metric on the actual
remaining vertex set, for arbitrary simultaneous vertex and edge failures. -/
theorem query_check [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (F : Fault V) (hu : u ∉ F.nodes) (hv : v ∉ F.nodes) (j : ℕ) :
    FixedStretch.dist H unitW F u v ≤ j ↔
      ((H.deleteEdges F.links).induce {x | x ∉ F.nodes}).edist ⟨u,hu⟩ ⟨v,hv⟩ ≤ j := by
  let S : Set V := {x | x ∉ F.nodes}
  let L := H.deleteEdges F.links
  let a : S := ⟨u,hu⟩
  let b : S := ⟨v,hv⟩
  change faultDistance L unitW F.nodes u v ≤ (j : ℝ≥0∞) ↔ (L.induce S).edist a b ≤ j
  rw [← ENNReal.ofReal_natCast, distance_le_iff_exists_walk L unitW
    (by intro; exact zero_le_one) F.nodes u v _ (Nat.cast_nonneg j)]
  constructor
  · rintro ⟨p,hp,ht⟩
    rw [unit_length] at ht
    have hle : p.length ≤ j := by exact_mod_cast ht
    have he := congrArg Walk.length (Walk.map_induce (s := S) p hp)
    rw [Walk.length_map] at he
    apply le_trans (edist_le (p.induce S hp))
    rw [he]
    exact_mod_cast hle
  · intro hd
    obtain ⟨q,hq⟩ := exists_walk_of_edist_ne_top (ne_of_lt
      (hd.trans_lt (WithTop.coe_lt_top j)))
    have hle : q.length ≤ j := by exact_mod_cast hq.trans_le hd
    refine ⟨q.map (Embedding.induce S).toHom,?_,?_⟩
    · intro x hx
      erw [Walk.support_map] at hx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      exact y.property
    · erw [unit_length, Walk.length_map]
      exact_mod_cast hle

end Consumer

namespace Consumer
open SimpleGraph FixedStretch VFTSpanners
open scoped ENNReal
variable {V : Type}

theorem failed [DecidableEq V] (G : SimpleGraph V) (F : Fault V) {a b : V}
    (h : a ∈ F.nodes ∨ b ∈ F.nodes) :
    FixedStretch.dist G unitW F a b = ⊤ := by
  apply top_unique
  apply le_iInf
  rintro ⟨p,hp⟩
  exact False.elim (h.elim (hp a p.start_mem_support) (hp b p.end_mem_support))

/-- Count rooted four-walks by splitting them at the opposite vertex.
All backtracks, rotations and coincidences are retained. -/
def four (G : SimpleGraph V) (a : V) :
    {p : G.Walk a a // p.length = 4} ≃
      Σ c : V, G.commonNeighbors a c × G.commonNeighbors a c where
  toFun
    | ⟨.cons ab (.cons bc (.cons cd (.cons da .nil))), _⟩ =>
      ⟨_, ⟨_,ab,bc.symm⟩, ⟨_,da.symm,cd⟩⟩
  invFun
    | ⟨_, ⟨_,ab,cb⟩, ⟨_,ad,cd⟩⟩ =>
      ⟨.cons ab (.cons cb.symm (.cons cd (.cons ad.symm .nil))),rfl⟩
  left_inv
    | ⟨.cons _ (.cons _ (.cons _ (.cons _ .nil))), _⟩ => rfl
  right_inv
    | ⟨_, ⟨_,_,_⟩, ⟨_,_,_⟩⟩ => rfl

attribute [local instance] Classical.propDecidable

theorem four_count [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (∑ a, (G.finsetWalkLength 4 a a).card) = meets G ∅ 2 := by
  unfold meets
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro a _
  erw [← G.card_set_walk_length_eq, Fintype.card_congr (four G a),Fintype.card_sigma]
  refine Finset.sum_congr rfl ?_
  intro c _
  have h : routes G ∅ 2 (a,c) = G.finsetWalkLength 2 a c := by simp [routes,Clear]
  erw [h,← G.card_set_walk_length_eq, Fintype.card_congr (G.walkLengthTwoEquivCommonNeighbors a c),
    Fintype.card_prod,sq]

end Consumer
