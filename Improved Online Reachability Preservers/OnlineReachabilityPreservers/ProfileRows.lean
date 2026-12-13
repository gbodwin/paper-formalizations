import OnlineReachabilityPreservers.ProfileJoin
import OnlineReachabilityPreservers.RowBandCriterion

/-! Through half cutoff eight, the concentration can be taken
entirely on a small set of paths. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Profile
open Finset
variable {N P k t : ℕ}

theorem rows_or_clean (paths : Fin P → List (Fin N))
    (ss : ∀ a, (paths a).Nodup) (ok : localOrderAdmissible true k paths)
    (pos : 0 < ∑ a, (paths a).length) (lo : 6 ≤ k) (hi : k ≤ 8) (t : ℕ) :
    let M := ∑ a, (paths a).length
    RowBand.Clean N P k M (t*RowBand.loss k (t*t)) ∨
      ∃ R ⊆ pieceIncidences paths univ, t*(R.image Prod.fst).card ≤ P ∧
        t*M ≤ t*R.card+M := by
  classical
  intro M
  change 0 < M at pos
  let B := univ.filter fun i => t*M < P*(paths i).length
  let S := pieceIncidences paths B
  let small := ∑ i ∈ Bᶜ, (paths i).length
  have eq : S.card+small = M := by
    rw [show S.card = _ from pieceIncidences_card ss B]
    exact sum_add_sum_compl _ _
  by_cases big : M ≤ t*small
  · left
    apply RowBand.Short.clean _ pos lo hi
    let short i := if i ∈ Bᶜ then paths i else []
    have sub (i) : (short i).Sublist (paths i) := by unfold short;split <;> simp
    have sum : ∑ i, (short i).length = small := by
      rw [← sum_filter_of_ne (p:=fun i => i ∈ Bᶜ) (fun i _ h => by
        by_contra bad
        simp only [short,ite_eq_right bad,List.length_nil,ne_eq,not_true_eq_false] at h)]
      have cut : univ.filter (fun i => i ∈ Bᶜ) = Bᶜ := by ext;simp
      rw [cut]
      exact sum_congr rfl fun i h => by simp only [short,ite_eq_left h]
    refine ⟨N,le_rfl,P,le_rfl,short,fun i => (sub i).nodup (ss i),
      localOrderAdmissible_of_sublist (half:=true) ss sub ok,by rw [sum];exact big,
      by rw [sum];omega,?_⟩
    intro i
    rw [sum,mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_left _ big)
    by_cases h : i ∈ Bᶜ
    · have good : P*(paths i).length ≤ t*M := by simpa [B] using h
      simpa only [short,ite_eq_left h] using good
    · simp only [short,ite_eq_right h,List.length_nil,mul_zero,Nat.zero_le]
  right
  have sub : S ⊆ pieceIncidences paths univ := by
    intro x hx
    exact mem_pieceIncidences.mpr ⟨mem_univ _,(mem_pieceIncidences.mp hx).2⟩
  refine ⟨S,sub,?_,?_⟩
  · have first : S.image Prod.fst ⊆ B := by
      intro i h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact (mem_pieceIncidences.mp hx).1
    apply (Nat.mul_le_mul_left _ (card_le_card first)).trans
    apply Nat.le_of_mul_le_mul_right _ pos
    calc
      _ = ∑ _i ∈ B, t*M := by rw [sum_const,smul_eq_mul];ring
      _ ≤ ∑ i ∈ B, P*(paths i).length :=
        sum_le_sum fun _ h => (mem_filter.mp h).2.le
      _ = P*S.card := by rw [← mul_sum,← pieceIncidences_card ss]
      _ ≤ P*M := Nat.mul_le_mul_left _ (by omega)
  · have h := congrArg (t * ·) eq
    rw [mul_add] at h
    omega

end OnlineReachabilityPreservers.Profile
