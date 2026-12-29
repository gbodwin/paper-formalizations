import Spanning.LevelCover

namespace Spanning.Levels
open Finset
variable {n : ℕ} {I : Input n} {p : Schedule I} {A B : ℕ}

/-- The two terminal conditions needed for counting. In particular no
condition on the total number of sampled edges is needed here. -/
structure SparseAtStop (p : Schedule I) (A B : ℕ) : Prop where
  few : ∀ v, (near p (stop p v) v).card ≤ A
  hit : ∀ v c, c ∈ near p (stop p v) v →
    B ≤ (adjacent p (stop p v) v c).card → ∃ w ∈ p.sample (stop p v) v,
      start p (stop p v) w = some c

theorem charge_small (s : SparseAtStop p A B) (bp : 0 < B)
    (v c : Vertex n) (a : c ∈ near p (stop p v) v) : (charge p v c).card ≤ B := by
  cases q : witness p v c with
  | some w => simp [charge,q]; exact bp
  | none =>
    have h : (adjacent p (stop p v) v c).card < B := by
      by_contra! bad
      obtain ⟨w,m,t⟩ := s.hit v c a bad
      obtain ⟨y,e⟩ := witness_exists p (mem_filter.mp a).2.1 m t
      rw [q] at e
      contradiction
    rw [charge,q]
    exact card_image_le.trans h.le

theorem terminal_cost (s : SparseAtStop p A B) (bp : 0 < B) (v : Vertex n) :
    (bill p v).card ≤ p.rounds + A*B := by
  apply (card_union_le ..).trans
  apply Nat.add_le_add
  · exact card_image_le.trans (card_range _).le
  · apply le_trans (card_biUnion_le_card_mul _ _ B (charge_small s bp v))
    exact Nat.mul_le_mul_right _ (s.few v)

theorem size_at_stop (s : SparseAtStop p A B) (bp : 0 < B) :
    (I.graph.filter fun e => lookup p e).card ≤ n*(p.rounds+A*B) := by
  apply (card_le_card (billed p)).trans
  simpa only [card_univ,Fintype.card_fin] using
    card_biUnion_le_card_mul univ (bill p) (p.rounds+A*B) (fun v _ => terminal_cost s bp v)

end Spanning.Levels
