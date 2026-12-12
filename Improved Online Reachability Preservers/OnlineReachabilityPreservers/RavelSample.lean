import OnlineReachabilityPreservers.RavelGuard

/-! Sampling pays for the slots as well as the incidences. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ravel
open Finset BlockSample
local notation "Before" => SourceAudit.BeforeIn
variable {n p M r : ℕ} {rows : Fin p → List (Fin n)}

theorem sample (nd : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture rows P z B)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (upper : (∑ i, (rows i).length) ≤ M) (wide : 100 ≤ M/p)
    (many : M ≤ 20*∑ i, (rest rows (M/p) i).card)
    (hr : 0 < r) (few : 200*charge rows (M/p) ≤ r*M) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (768000*((100*(8*r))*(4*1600)))*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let L := M/p
  have pos : 0 < L := Nat.div_pos long hp
  obtain ⟨J,ord,fin,a,cost,keep⟩ := assemble nd pos (Nat.mul_div_le M p) upper many
  let K := ∑ j, (a.parts j).length
  obtain ⟨up,weight⟩ := a.bounds nd
  have few' : 2*(∑ t ∈ pieceIncidences a.parts univ, (a.ban t).card) ≤ r*K := by
    unfold L at weight
    have h := few.trans (Nat.mul_le_mul_left r keep)
    rw [mul_left_comm r 100] at h
    unfold K
    omega
  have slots : Fintype.card J * (L/100) ≤ 3*K := by
    have h := (Nat.mul_le_mul_left (Fintype.card J) (Nat.div_mul_le_self L 100)).trans cost
    rw [← mul_assoc] at h
    unfold K
    omega
  have ss (j) := (a.sub j).nodup (nd _)
  obtain ⟨S,B,gain,room,cap⟩ := sample_pieces a.parts ss a.label a.ban
    (fun t h => a.separate nd t (mem_pieceIncidences.mp h).2) hr few' slots
  let cut (j : B) := masked a.parts a.label a.ban S j.val
  have sub (j : B) : (cut j).Sublist (a.parts j.val) := List.filter_sublist
  refine halfSix_capacity_trim (r := 100*(8*r)) cut (fun j => (sub j).nodup (ss _))
    (a.guard nd free unique safe S B) hn hp dense long le_rfl (by decide : 0 < 1600) ?_
    (fun j => (sub j).length_le.trans (a.width _)) ?_ (cap.trans (up.trans upper))
  · have w : L ≤ L/100 * 200 := by unfold L; omega
    have h := Nat.mul_le_mul_left (Fintype.card B) w
    rw [← mul_assoc] at h
    exact h.trans ((Nat.mul_le_mul_right 200 room).trans_eq (by unfold cut; ring))
  rw [mul_assoc 100]
  exact keep.trans (Nat.mul_le_mul_left _ gain)

end OnlineReachabilityPreservers.Ravel
