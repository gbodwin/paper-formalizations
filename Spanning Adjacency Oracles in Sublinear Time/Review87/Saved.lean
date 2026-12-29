import Spanning.LevelPaperSize

/-! PDF p. 28. Bound stored edges alone on the original joint good event.
No conditioning on a rare finalization event is used. -/
namespace Spanning.Levels.Review87
open Finset
variable {n k A B : ℕ} {I : Input n} {p : Schedule I}

def storedBy (p : Schedule I) (v : Vertex n) :=
  attachments p v ∪ (near p (stop p v) v).image
    (fun c => key v ((witness p v c).getD v))

theorem covers {v w : Vertex n} (h : record p v w) : key v w ∈ storedBy p v := by
  have g := (saved_sub p) (recorded_key p h)
  rcases h with ⟨t,lt,_,_,q⟩|⟨c,r⟩
  · exact mem_union_left _ (mem_image.mpr ⟨t,mem_range.mpr lt,by rw [q]; rfl⟩)
  · obtain ⟨d,_,e⟩ := witness_ok p r
    exact mem_union_right _ (mem_image.mpr ⟨c,(belongs p g e d).2,by rw [r]; rfl⟩)

theorem stored_bound (h : SparseAtStop p A B) : (saved p).card ≤ n*(p.rounds + A) := by
  have sub : saved p ⊆ univ.biUnion (storedBy p) := by
    intro e he
    obtain ⟨_,v,w,rfl,g⟩ := mem_filter.mp he
    exact mem_biUnion.mpr ⟨v,mem_univ _,covers g⟩
  apply (card_le_card sub).trans
  have per (v : Vertex n) (_ : v ∈ univ) : (storedBy p v).card ≤ p.rounds + A := by
    apply (card_union_le ..).trans
    exact Nat.add_le_add (card_image_le.trans (card_range _).le)
      (card_image_le.trans (h.few v))
  simpa only [card_univ,Fintype.card_fin] using
    card_biUnion_le_card_mul univ (storedBy p) (p.rounds+A) per

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {ρ r : K}

/-- Stored edges cost a single quota per vertex. Unrecorded YES
edges in the full size estimate can cost an additional factor ⌈ρ⌉. -/
theorem page28 (I : Input n) (hn : 2 ≤ n) (le : k+1 ≤ n)
    (h : 1 ≤ r) (e : r^(k+1) = n) (hp : 1 ≤ ρ) :
    let j := Nat.clog 2 n*100
    let A := quota ⌈r⌉₊ ⌈ρ⌉₊ j
    (paper (selection h) I k ρ j).prob (fun a =>
       n*(k+1+A) < (saved (plan I a)).card ∨
       ∃ v, A < (near (plan I a) (stop (plan I a) v) v).card) ≤ 1/(n:K)^95 := by
  intro j A
  apply le_trans _ ((paper_bound I h e hp j (Nat.le_ceil r)).trans (round_error hn le))
  apply Law.prob_mono
  intro a bad
  by_contra clean
  have u := (regular_of_clean I a clean).sparse
  rcases bad with large|⟨v,large⟩
  · exact (not_lt.mpr (stored_bound u)) large
  · exact (not_lt.mpr (u.few v)) large

end Spanning.Levels.Review87
