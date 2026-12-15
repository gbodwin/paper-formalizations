import OnlineReachabilityPreservers.ZoneLindenJoint

/-! Maximizing squared incidence mass per rectangle area gives both subset estimates. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Linden
open Finset SharedBins Kestrel
variable {n p M k r q t : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}
  {C : Finset (Fin n)} {B : Finset (Fin p)}

def Optimal (rows : Fin p → List (Fin n)) (C : Finset (Fin n)) (B : Finset (Fin p)) : Prop :=
  ∀ S : Finset (Fin n), ∀ T : Finset (Fin p),
    C.card*B.card*(mass (box rows S T))^2 ≤ S.card*T.card*(mass (box rows C B))^2

theorem whole : box rows univ univ = rows := by
  funext i
  simp [box]

theorem Optimal.product (opt : Optimal rows C B) :
    mass rows*C.card*(mass rows*B.card) ≤ n*mass (box rows C B)*(p*mass (box rows C B)) := by
  have h := opt univ univ
  rw [whole,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin] at h
  nlinarith only [h]

theorem Optimal.left (opt : Optimal rows C B) (ss : ∀ i, (rows i).Nodup)
    (pb : 0 < B.card) : Weak (hits (box rows C B)) C.card (mass (box rows C B)) := by
  intro S
  have eq : (∑ v ∈ S, (hits (box rows C B) v).card) = mass (box rows (S ∩ C) B) := by
    rw [columns ss, ← filter_mem_eq_inter, sum_filter]
    exact sum_congr rfl fun v _ => by by_cases u : v ∈ C <;> simp [column,u]
  rw [eq]
  apply Nat.le_of_mul_le_mul_left _ pb
  have sub : (S ∩ C).card ≤ S.card := card_le_card inter_subset_left
  nlinarith only [opt (S ∩ C) B,Nat.mul_le_mul_right (B.card*mass (box rows C B)^2) sub]

theorem Optimal.right (opt : Optimal rows C B) (ss : ∀ i, (rows i).Nodup)
    (pc : 0 < C.card) : Weak (SharedBins.marks (box rows C B)) B.card (mass (box rows C B)) := by
  intro T
  have eq : (∑ i ∈ T, (SharedBins.marks (box rows C B) i).card) = mass (box rows C (T ∩ B)) := by
    rw [rowsSum ss, ← filter_mem_eq_inter, sum_filter]
    exact sum_congr rfl fun i _ => by by_cases u : i ∈ B <;> simp [row,u]
  rw [eq]
  apply Nat.le_of_mul_le_mul_left _ pc
  have sub : (T ∩ B).card ≤ T.card := card_le_card inter_subset_left
  nlinarith only [opt C (T ∩ B),Nat.mul_le_mul_right (C.card*mass (box rows C B)^2) sub]

end OnlineReachabilityPreservers.Linden
