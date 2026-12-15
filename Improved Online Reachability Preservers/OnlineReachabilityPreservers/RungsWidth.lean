import OnlineReachabilityPreservers.RungsPair

/-! Select one width when the marked positions carry at least a twentieth of the mass. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Rungs
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p L t M : ℕ} {rows : Fin p → List (Fin n)}
    {T : Fin p → Finset (Fin n)}

theorem select_width (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture rows P z B)
    (hp : 0 < p) (long : p ≤ M) (cap : (∑ i, (rows i).length) ≤ M)
    (sub : ∀ i, T i ⊆ (rows i).toFinset) (big : M ≤ 20*∑ i, (T i).card)
    (ht : 0 < t) (no : ¬ Chain (ceiling rows (M/p)) (levels rows (M/p) T) t t t) :
    ∃ W ≥ M/p, ∃ m c : Fin p → ℕ,
      M ≤ 640*t*(∑ i, m i) ∧ (∑ i, c i) ≤ 8*M ∧ (∑ i, c i) ≤ 1280*(∑ i, m i) ∧
      ∀ i, ChargedRowPack rows i W (m i) (c i) := by
  let L := M/p
  have pos : 0 < L := Nat.div_pos long hp
  obtain ⟨w,test⟩ := choose_menu (bounded rows L T) ht no
  choose u C F pay wide narrow using fun i =>
    pair (ss i) free unique safe pos ht (sub i) w (test i)
  have enough := sum_le_sum (s := univ) fun i _ => pay i
  rw [sum_add_distrib,← mul_sum,← mul_sum] at enough
  by_cases many : M ≤ 40*(t*∑ i, F i)
  · refine ⟨L,le_rfl,F,fun i => 2*((rows i).length/t),?_,?_,?_,narrow⟩
    · rw [mul_assoc];omega
    · rw [← mul_sum]
      have h := (sum_le_sum (s := univ) fun i _ => Nat.div_le_self (rows i).length t).trans cap
      omega
    · apply Nat.le_of_mul_le_mul_left _ ht
      rw [← mul_sum,mul_left_comm t 2,mul_left_comm t 1280]
      have h : t*(∑ i, (rows i).length/t) ≤ M := by
        rw [mul_sum]
        exact (sum_le_sum fun i _ => Nat.mul_div_le (rows i).length t).trans cap
      omega
  let D (i : Fin p) := 4*((rows i).length + L)
  have room : (∑ i, D i) ≤ 8*M := by
    unfold D
    rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    have : p*L ≤ M := Nat.mul_div_le M p
    omega
  have supply : M ≤ 40*∑ i, 2*C i := by rw [← mul_sum];omega
  obtain ⟨j,large,fit⟩ := charged_choice u (fun i => 2*C i) D ht (hp.trans_le long) supply room
  have twice (i) : (if u i = j then 2*C i else 0) = 2*(if u i = j then C i else 0) := by
    split <;> simp
  simp_rw [twice,← mul_sum] at large fit
  refine ⟨L*2^(exponent w j),Nat.le_mul_of_pos_right _ (by positivity),
    fun i => if u i = j then C i else 0,fun i => if u i = j then D i else 0,?_,?_,fit.trans_eq (by ring),?_⟩
  · exact large.trans_eq (by ring)
  · exact (sum_le_sum fun i _ => (show (if u i = j then D i else 0) ≤ D i from
      by split <;> simp)).trans room
  intro i
  by_cases e : u i = j
  · subst j
    simpa only [↓reduceIte] using wide i
  simp only [e,↓reduceIte]
  exact ChargedRowPack.empty ..

end OnlineReachabilityPreservers.Rungs
