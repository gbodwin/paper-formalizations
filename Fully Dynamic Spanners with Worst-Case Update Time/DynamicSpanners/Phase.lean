import DynamicSpanners.Refresh

namespace DynamicSpanners.Phase
open Finset
variable {V : Type*} [LinearOrder V]

/-- Given the old shrinking part and the new graph, move one surviving edge. -/
def shrink (R G : Graph V) : Graph V := (R ∩ G) \ pick (R ∩ G)

def grow (R G : Graph V) : Graph V := G \ shrink R G

theorem split_spec (R G : Graph V) :
    Disjoint (shrink R G) (grow R G) ∧ shrink R G ∪ grow R G = G := by
  refine ⟨disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a,?_⟩
  ext
  simp only [grow,shrink,mem_union,mem_sdiff,mem_inter]
  grind

theorem drops_one (R G : Graph V) : (shrink R G).card ≤ R.card - 1 := by
  by_cases h : (R ∩ G).Nonempty
  · unfold shrink
    rw [card_sdiff_of_subset (pick_sub _)]
    have b : (R ∩ G).card ≤ R.card := card_le_card inter_subset_left
    have a := card_pos.mpr (picked h)
    omega
  · simp [shrink, not_nonempty_iff_eq_empty.mp h]

theorem step_cost (R L G : Graph V) (dis : Disjoint R L) :
    edits R (shrink R G) ≤ edits (R ∪ L) G + 1 ∧
    edits L (grow R G) ≤ edits (R ∪ L) G + 1 := by
  have one := pick_one (R ∩ G)
  have lost : R \ shrink R G ⊆ ((R ∪ L) \ G) ∪ pick (R ∩ G) := by
    intro x
    simp only [shrink,mem_sdiff,mem_inter,mem_union]
    grind
  have zero : shrink R G \ R = ∅ := by
    ext; simp [shrink]; grind
  have old : L \ grow R G ⊆ (R ∪ L) \ G := by
    intro x
    have df : x ∈ R → x ∈ L → False := fun a b => disjoint_left.mp dis a b
    simp only [grow,shrink,mem_sdiff,mem_inter,mem_union]
    grind
  have add : grow R G \ L ⊆ (G \ (R ∪ L)) ∪ pick (R ∩ G) := by
    intro x
    simp only [grow,shrink,mem_sdiff,mem_inter,mem_union]
    grind
  have l := (card_le_card lost).trans (card_union_le ..)
  have a := (card_le_card add).trans (card_union_le ..)
  have o := card_le_card old
  unfold edits
  rw [zero,card_empty]
  omega

def finish (R : Graph V) (gs : List (Graph V)) := gs.foldl shrink R

theorem exhaustion (R : Graph V) (gs : List (Graph V)) :
    (finish R gs).card ≤ R.card - gs.length := by
  induction gs generalizing R with
  | nil => simp [finish]
  | cons g gs ih =>
    exact (ih (shrink R g)).trans (by
      rw [List.length_cons]; have := drops_one R g; omega)

theorem after_phase [Fintype V] (R : Graph V) (gs : List (Graph V))
    (h : (Fintype.card V)^2 ≤ gs.length) : finish R gs = ∅ := by
  have bound : R.card ≤ Fintype.card V ^ 2 := by
    have s : R ⊆ (univ : Finset V) ×ˢ univ := by intro x _; simp
    simpa [Nat.pow_two] using card_le_card s
  exact card_eq_zero.mp (Nat.eq_zero_of_le_zero ((exhaustion R gs).trans
    (Nat.sub_eq_zero_of_le (bound.trans h)).le))

theorem union_spanners {R G H K : Graph V} {k a : ℕ}
    (s : Sub H (shrink R G)) (c : Covers k (shrink R G) H)
    (t : Sub K (grow R G)) (d : Covers k (grow R G) K)
    (h : H.card ≤ a) (j : K.card ≤ a) :
    Spanner k G (H ∪ K) ∧ (H ∪ K).card ≤ 2*a := by
  have u := (split_spec R G).2
  have e := decompose c d
  have f : Sub (H ∪ K) (shrink R G ∪ grow R G) := sub_union
    (s.trans (.of_subset subset_union_left)) (t.trans (.of_subset subset_union_right))
  rw [u] at e f
  exact ⟨adjacency f e, (card_union_le ..).trans (by rw [Nat.two_mul]; exact Nat.add_le_add h j)⟩

end DynamicSpanners.Phase
