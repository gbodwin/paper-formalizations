import OnlineReachabilityPreservers.QuillRegion

/-! Bound the total number of failed requests, then reverse the two sums. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Quill
open Finset Corner
local notation "Before" => SourceAudit.BeforeIn
variable {n p k q B i j t C M : ℕ} {rows : Family n p} {S : Finset (Point n p)}
variable [NeZero q]
open Classical in
noncomputable def failures (rows : Family n p) (k : ℕ) (S : Finset (Point n p))
    (f : Palette n p q) := S.filter fun e => ¬ Joint rows k S e (boxOf e f)

theorem failed (ss : ∀ i, (rows i).Nodup) (full : FullMaximum n p k B)
    (sub : S ⊆ pieceIncidences rows univ) (f : Palette n p q) :
    (failures rows k S f).card ≤ 4*q*B := by
  classical
  let low (a : Role) := S.filter fun e => ¬ Can rows k S e (boxOf e f) a
  have bound (a) : (low a).card ≤ q*B :=
    missing ss full sub f a (filter_subset _ _) fun _ h => (mem_filter.mp h).2
  let a := low .sourceRiver
  let b := low .targetRiver
  let c := low .firstArc
  let d := low .lastArc
  have inc : failures rows k S f ⊆ (a ∪ b) ∪ (c ∪ d) := by
    intro e m
    obtain ⟨on,no⟩ := mem_filter.mp m
    obtain ⟨r,bad⟩ := not_forall.mp no
    simp only [a,b,c,d,low,mem_union,mem_filter,on,true_and]
    cases r <;> tauto
  refine (card_le_card inc).trans ((card_union_le ..).trans ?_)
  exact (Nat.add_le_add (card_union_le ..) (card_union_le ..)).trans
    ((Nat.add_le_add (Nat.add_le_add (bound .sourceRiver) (bound .targetRiver))
      (Nat.add_le_add (bound .firstArc) (bound .lastArc))).trans_eq (by ring))

theorem sum_failure (ss : ∀ i, (rows i).Nodup) (full : FullMaximum n p k B)
    (sub : S ⊆ pieceIncidences rows univ) (q : ℕ) [NeZero q] :
    ∑ e ∈ S, ((wins rows k q S e)ᶜ).card ≤ Fintype.card (Palette n p q) * (4*q*B) := by
  classical
  have eq (e) : (wins rows k q S e)ᶜ =
      univ.filter (fun f : Palette n p q => ¬ Joint rows k S e (boxOf e f)) := by
    ext f; simp [wins]
  calc
    _ = ∑ f : Palette n p q, (failures rows k S f).card := by
      simp only [eq,failures,card_filter]
      rw [sum_comm]
    _ ≤ ∑ _f : Palette n p q, 4*q*B := sum_le_sum fun f _ => failed ss full sub f
    _ = _ := by simp

end OnlineReachabilityPreservers.Comparison.Quill
