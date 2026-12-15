import OnlineReachabilityPreservers.QuillFresh

/-! Adaptive extensions with all four roles in the next incidence set. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Quill
open Finset Corner
local notation "Before" => SourceAudit.BeforeIn
variable {n p k q B i j t C M : ℕ} {rows : Family n p} {S : Finset (Point n p)}
variable [NeZero q]

def Chain (rows : Family n p) (k q : ℕ) : ℕ → Finset (Point n p) → Prop
  | 0, _ => True
  | j+1, A => ∃ T ⊆ pieceIncidences rows univ, A ⊆ T ∧
      (∀ e ∈ A, Flexible rows k q T e) ∧ Chain rows k q j T

theorem extend (rows : Family n p) (k q j : ℕ) [NeZero q] :
    Chain rows k q j (level rows k q j) := by
  induction j with
  | zero => rw [Chain];trivial
  | succ j ih =>
    rw [Chain]
    exact ⟨_,within rows k q j,prior ..,fun _ on => flexible on,ih⟩

theorem supply (ss : ∀ i, (rows i).Nodup) (full : FullMaximum n p k B)
    (q j : ℕ) [NeZero q] :
    ∃ A ⊆ pieceIncidences rows univ, mass rows ≤ A.card + j*(8*q)*B ∧
      Chain rows k q j A :=
  ⟨_,within ..,account ss full q j,extend rows k q j⟩

omit [NeZero q] in
theorem respond (h : Chain rows k q (j+1) S) {e : Point n p} (on : e ∈ S)
    {F : Finset (Mask n p)} {w : Mask n p → ℚ} (request : Cheap e q F w) :
    ∃ T ⊆ pieceIncidences rows univ, S ⊆ T ∧
      (∃ R, Joint rows k T e R ∧ bill F w R < 1) ∧ Chain rows k q j T := by
  rw [Chain] at h
  obtain ⟨T,sub,more,flex,next⟩ := h
  exact ⟨T,sub,more,flex e on F w request,next⟩

theorem poor (ss : ∀ i, (rows i).Nodup) (full : FullMaximum n p k B)
    (two : 2 ≤ k) (free : HalfBridgeFree (Before rows) k)
    (sub : S ⊆ pieceIncidences rows univ)
    (low : ∀ e ∈ S, ∃ a, 2*(keys rows k (pieceIncidences rows univ) e a).card ≤ q^4) :
    S.card ≤ 8*q*B := by
  let U := pieceIncidences rows univ
  let A := level rows k q 1
  have off : S ⊆ U \ A := by
    intro e m
    refine mem_sdiff.mpr ⟨sub m,fun he => ?_⟩
    obtain ⟨a,few⟩ := low e m
    have h := flexible (j := 0) he
    rw [level] at h
    exact few.not_gt (fourth h two free a)
  have ac : A ⊆ U := within ..
  have eq := card_sdiff_add_card_eq_card ac
  have hc : U.card ≤ A.card + 8*q*B := step ss full (S := U) Subset.rfl q
  exact (card_le_card off).trans (by omega)

end OnlineReachabilityPreservers.Comparison.Quill
