import OnlineReachabilityPreservers.SpanTrim

/-! A radius parameter for cleaning full-bridge-free paths.
Removing cycles on at most g+3 distinct rows suffices for output cutoff 2g+13. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
local notation "Before" => SourceAudit.BeforeIn
open Finset

def spanRadiusLoss (g : ℕ) : ℕ :=
  let C := 4*(2*g+7)*(2*g+9)
  (4*(g+2))^(g+2) * (16*(C*(4*(2*C))))

def spanReserveLoss (g k : ℕ) : ℕ :=
  let C := Span.selectionCost g k
  (4*(g+2))^(g+2) * (16*(C*(4*(2*C))))

/-- The input must exclude bridges both at the intended output cutoff
and at the cutoff needed for the preliminary removal of short cycles. -/
theorem regularization_list_output_average_full_reserve {n p g k : ℕ}
    (lo : g+7 ≤ k) (hi : k ≤ 2*g+13)
    (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) (max k ((g+2)*(g+3)+1)))
    (positive : 0 < ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) k ∧
      M ≤ spanReserveLoss g k * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  intro M
  change 0 < M at positive
  have present : (pieceIncidences rows univ).Nonempty :=
    card_pos.mp ((pieceIncidences_card ss univ).symm ▸ positive)
  obtain ⟨⟨i,z⟩,_⟩ := present
  have hn := Nat.zero_lt_of_lt z.isLt
  have hp := Nat.zero_lt_of_lt i.isLt
  let F := (4*(g+2))^(g+2)
  have pos : 0 < F := by unfold F; positivity
  by_cases small : M ≤ F * max n p
  · have bound : M ≤ F * max (min n M) (min p M) := by
      by_cases inside : max n p ≤ M
      · rw [min_eq_left (show n ≤ M by omega),min_eq_left (show p ≤ M by omega)]
        exact small
      rw [show max (min n M) (min p M) = M by omega]
      exact Nat.le_mul_of_pos_left M pos
    obtain ⟨v,hv,q,hq,out,nd,ok,mass,cap,caps⟩ :=
      regularization_list_output_average_of_linear_mass_with_factor (k := k) false
        (lt_min hn positive) (lt_min hp positive) (min_le_right n M) (min_le_right p M) bound
    have posC := Span.selectionCost_pos g k
    have low : F ≤ spanReserveLoss g k := Nat.le_mul_of_pos_right _ (by positivity)
    exact ⟨v,hv.trans (min_le_left ..),q,hq.trans (min_le_left ..),out,nd,ok,
      mass.trans (Nat.mul_le_mul_right _ low),cap,caps⟩
  obtain ⟨kept,sub,mass,cycle⟩ :=
    Detour.eliminate_cycles rows ss (by omega : 0 < g+2)
      (fun _ le => free (le.trans (le_max_right ..)))
  have nd (i) := (sub i).nodup (ss i)
  have ok : BridgeFree (Before kept) k :=
    localOrderAdmissible_of_sublist (paths := rows) (kept := kept) (k := k) (half := false)
      ss sub (show BridgeFree (Before rows) k from fun _ le => free (le.trans (le_max_left ..)))
  have one := cycle.unique (by omega) (fun _ le => ok (le.trans lo))
  let K := ∑ i, (kept i).length
  have lower : M ≤ F*K := mass
  have room : max n p ≤ K := le_of_not_gt fun bad =>
    small (lower.trans (Nat.mul_le_mul_left F bad.le))
  have upper : K ≤ M := sum_le_sum fun i _ => (sub i).length_le
  obtain ⟨v,hv,q,hq,out,simple,legal,low,cap,caps⟩ :=
    Span.trim (g := g) kept nd ⟨one,cycle,ok,lo,hi⟩ hn hp
      ((le_max_left ..).trans room) ((le_max_right ..).trans room)
  refine ⟨v,hv,q,hq,out,simple,legal,?_,cap.trans upper,caps⟩
  unfold spanReserveLoss
  dsimp only
  rw [mul_assoc]
  exact lower.trans (Nat.mul_le_mul_left F low)

/-- The input must exclude bridges both at the intended output cutoff
and at the cutoff needed for the preliminary removal of short cycles. -/
theorem regularization_list_output_average_full_radius {n p g k : ℕ}
    (lo : g+7 ≤ k) (hi : k ≤ 2*g+12)
    (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) (max k ((g+2)*(g+3)+1)))
    (positive : 0 < ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) k ∧
      M ≤ spanRadiusLoss g * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  have same : spanReserveLoss g k = spanRadiusLoss g := by
    simp only [spanReserveLoss,spanRadiusLoss,Span.selectionCost,ite_eq_left hi]
  rw [← same]
  exact regularization_list_output_average_full_reserve (g := g) lo (by omega) rows ss free positive

end OnlineReachabilityPreservers
