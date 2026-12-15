import OnlineReachabilityPreservers.WillowAshFlat

/-! A dense view without scored nests gives equal lengths, including when many scores are local. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ash
open Finset Comparison HalfCrossing Crest Willow
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Family n p} {i : Fin p} {x y z w : Fin n}
variable {f : Score n p} {S T : Finset (Cell n p)} {M r : ℕ}

theorem count (s : Sound src) (sub : S ⊆ pieceIncidences src univ) :
    mass (view src S) = S.card := by
  rw [by_fibers S]
  apply sum_congr rfl
  intro j _
  have same : (view src S j).toFinset = fiber S j := by
    ext x
    simp only [view,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨(mem_pieceIncidences.mp (sub (fiber_mem.mp h))).2,h⟩⟩
  rw [← List.toFinset_card_of_nodup ((view_sub src S j).nodup (s.1 j)),same]

def loss (r : ℕ) := max (Willow.charge (2*r)) (charge (2*r))

theorem retained (s : Sound src) (sub : S ⊆ pieceIncidences src univ)
    (hp : 0 < p) (long : p ≤ M) (cap : mass src ≤ M) (low : M ≤ r*S.card)
    (q : Window src (view src S) (M/p) f)
    (clear : ∀ v ∈ S, ∀ x, ¬ Nest src (view src S) (M/p) f v.1 v.2 x) :
    RowBand.Flat n p 6 M (loss r) := by
  let far (v : Cell n p) := f v.1 v.2 < block src (M/p) v.1 v.2
  let A := S.filter far
  let B := S.filter fun v => ¬ far v
  have size : A.card + B.card = S.card := card_filter_add_card_filter_not ..
  by_cases enough : M ≤ 2*r*B.card
  · refine (Willow.retained s ((filter_subset _ _).trans sub) hp long cap enough ?_).weaken
      (le_max_left ..)
    intro v hv
    exact (q.down s (filter_subset _ _)).near (s.1 _) (view_sub src B _)
      (le_of_not_gt (mem_filter.mp hv).2)
  have big : M ≤ 2*r*mass (view src A) := by
    rw [count (S := A) s ((filter_subset _ _).trans sub)]
    rw [← size,mul_add] at low
    rw [mul_assoc] at enough ⊢
    omega
  have mem {i z} (h : z ∈ view src A i) : (i,z) ∈ A :=
    fiber_mem.mp (of_decide_eq_true (List.mem_filter.mp h).2)
  refine (flat s.1 (view_sub src A) (s.restrict (view_sub src A)) hp long cap big
    (q.down s (filter_subset _ _)) (fun i z h => (mem_filter.mp (mem h)).2) ?_).weaken
      (le_max_right ..)
  intro i z h x e
  exact clear (i,z) (mem_filter.mp (mem h)).1 x (e.mono s (filter_subset _ _))

end OnlineReachabilityPreservers.Ash
