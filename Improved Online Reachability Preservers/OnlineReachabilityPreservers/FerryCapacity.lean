import OnlineReachabilityPreservers.FerryGrowth

/-! The masked separator estimate forces a packing with only one factor of the divisor. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator.Ferry
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p k C B M D r : ℕ} {rows : Family n p}

theorem count (pos : 0 < M) (two : 2 ≤ D) (cap : r*(320*D) ≤ min n p)
    {z : ℕ} (enough : D*M ≤ 8*((2*D+1)*(M/(min n p+1)))*(z*(16*D-1))) :
    r+1 ≤ z := by
  by_contra! low
  let q := M/(min n p+1)
  have cost : r*(320*D)*q < M := by
    by_cases zero : q = 0
    · simpa [zero] using pos
    exact (Nat.mul_lt_mul_of_pos_right (show r*(320*D) < min n p+1 by omega)
      (Nat.pos_of_ne_zero zero)).trans_le (Nat.mul_div_le M (min n p+1))
  have pay : D*M ≤ D*(r*(320*D)*q) := calc
    _ ≤ 8*((2*D+1)*q)*(z*(16*D-1)) := enough
    _ ≤ 8*((2*D+1)*q)*(r*(16*D)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
    _ = (128*(2*D+1))*(q*r*D) := by ring
    _ ≤ (320*D)*(q*r*D) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  exact pay.not_gt (Nat.mul_lt_mul_of_pos_left cost (by omega))

def StrongRoutes (rows : Family n p) : Prop :=
  let E := pieceIncidences rows univ
  let M := mass rows
  ∀ S ⊆ E, ∀ T ⊆ E, Disjoint S T → M ≤ 10*S.card → M ≤ 10*T.card →
    ∀ r, r * (320*divisor M) ≤ min n p →
      ∃ F, Packed E S T (16*divisor M) F ∧ F.card = r+1

theorem routes (h : Minimum n p k C (mass rows) B) (ss : ∀ i, (rows i).Nodup)
    (legal : HalfBridgeFree (Before rows) k) (pos : 0 < mass rows) :
    StrongRoutes rows := by
  unfold StrongRoutes
  intro E M S sl T tr apart left right r cap
  let D := divisor M
  let H := 16*D-1
  have two : 2 ≤ D := by
    unfold D divisor
    exact Nat.mul_le_mul (show 1 ≤ _ from Nat.succ_pos _) (show 2 ≤ _ by omega)
  have big : 0 < M := pos
  obtain ⟨x,m⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨u,v,f,W,plan⟩ := assignment (S := Touch S) ⟨.inl x.2,x,m,Or.inl rfl⟩ (Along E) (Touch T) H
  obtain ⟨F,pack,eq⟩ := plan.bundle sl tr apart
  have len : H+1 = 16*D := by unfold H;omega
  rw [len] at pack
  apply reduce pack
  rw [eq]
  apply count big two cap
  have upper : M ≤ 10*(M-size E S v (14*D)) := by
    have le := card_le_card (outside plan.toLevels tr apart (show 14*D ≤ H by unfold H;omega))
    rw [card_sdiff_of_subset (show ball E S v (14*D) ⊆ E from filter_subset _ _),
      show E.card = M from pieceIncidences_card ss univ] at le
    exact right.trans (Nat.mul_le_mul_left _ le)
  have lower : M ≤ 10*size E S v 0 :=
    left.trans (Nat.mul_le_mul_left _ (card_le_card (inside sl)))
  have high := growth big (rises E S v) lower upper (layer h ss legal plan.toLevels)
  have fee := charge_all plan
  rw [len] at fee
  exact high.trans (Nat.mul_le_mul_left _ fee)

end OnlineReachabilityPreservers.Comparison.Separator.Ferry
