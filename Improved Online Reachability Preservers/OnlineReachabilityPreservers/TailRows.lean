import OnlineReachabilityPreservers.RowBandCleaning
import OnlineReachabilityPreservers.PowerProjection

/-! Either many incidences fit under one length cap, or at least half
of the mass is supported on few paths. The path order is preserved. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Tail
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p k C : ℕ}

theorem rows_or_tail (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) k)
    (positive : 0 < ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    RowBand.Short n p k M 2 (2*C) ∨
      ∃ T ⊆ pieceIncidences rows univ, M < 2*T.card ∧ C*(T.image Prod.fst).card ≤ p := by
  intro M
  change 0 < M at positive
  let long (i) := C*M < p*(rows i).length
  let A := univ.filter long
  let T := pieceIncidences rows A
  have exactMass : T.card = ∑ i ∈ A, (rows i).length := pieceIncidences_card ss _
  have sub : T ⊆ pieceIncidences rows univ := by
    intro a ha
    exact mem_pieceIncidences.mpr ⟨mem_univ _,(mem_pieceIncidences.mp ha).2⟩
  by_cases high : M < 2*T.card
  · right
    refine ⟨T,sub,high,?_⟩
    have occ : T.image Prod.fst ⊆ A := by
      intro i hi
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      exact (mem_pieceIncidences.mp ha).1
    have total : T.card ≤ M := (card_le_card sub).trans_eq (pieceIncidences_card ss _)
    apply Nat.le_of_mul_le_mul_right _ positive
    calc
      _ ≤ C*A.card*M := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (card_le_card occ))
      _ = ∑ _i ∈ A, C*M := by rw [sum_const,smul_eq_mul]; ring
      _ ≤ ∑ i ∈ A, p*(rows i).length :=
        sum_le_sum fun i hi => (show C*M < p*(rows i).length from (mem_filter.mp hi).2).le
      _ = p*T.card := by rw [← mul_sum,exactMass]
      _ ≤ p*M := Nat.mul_le_mul_left _ total
  left
  let out (i) := if long i then [] else rows i
  have inside (i) : (out i).Sublist (rows i) := by simp only [out]; split <;> simp
  let K := ∑ i, (out i).length
  have splitMass : T.card + K = M := by
    rw [exactMass]
    simp only [K,A,sum_filter,out,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by split <;> simp
  refine ⟨n,le_rfl,p,le_rfl,out,fun i => (inside i).nodup (ss i),
    localOrderAdmissible_of_sublist (half:=true) ss inside free,
    show M ≤ 2*K by omega,show K ≤ M by omega,fun i => ?_⟩
  have cap : p*(out i).length ≤ C*M := by
    unfold out
    split
    · simp
    · rename_i neg
      exact le_of_not_gt neg
  exact cap.trans ((Nat.mul_le_mul_left C (show M ≤ 2*K by omega)).trans_eq (by ring))

end OnlineReachabilityPreservers.Tail
