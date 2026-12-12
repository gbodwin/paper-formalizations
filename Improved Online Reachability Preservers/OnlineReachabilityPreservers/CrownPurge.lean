import OnlineReachabilityPreservers.CrownCount

/-! Removing terminals after clipping makes both vertex and path splitting safe. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Crown
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M h : ℕ}

theorem quartic {B : ℕ} (hn : 0 < n) (hp : 0 < p)
    (dense : 30*n ≤ M) (long : 30*p ≤ M)
    (volume : 30 * (h+1) * 60^3 * n^3 * p^2 ≤ M^4)
    (counted : B * (M/(30*n)) * (M/(30*p)) * (M/(30*n)) ≤ (h+1)*(n*p)) :
    30*B ≤ M := by
  let D := M/(30*n)
  let L := M/(30*p)
  have d : M ≤ 2*(30*n)*D := Fork.twice (by omega) dense
  have l : M ≤ 2*(30*p)*L := Fork.twice (by omega) long
  have pos : 0 < M := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < M*M*M by positivity)
  calc
    _ ≤ 30*B*((2*(30*n)*D)*(2*(30*p)*L)*(2*(30*n)*D)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul d l) d)
    _ = 30*60^3*n^2*p*(B*D*L*D) := by ring
    _ ≤ 30*60^3*n^2*p*((h+1)*(n*p)) := Nat.mul_le_mul_left _ counted
    _ = 30 * (h+1) * 60^3 * n^3 * p^2 := by ring
    _ ≤ M^4 := volume
    _ = _ := by ring

theorem purge (rows : Fin p → List (Fin n))
    (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h)
    (free : HalfBridgeFree (Before rows) (h+4))
    (hn : 0 < n) (hp : 0 < p) (dense : 30*n*(h+1) ≤ ∑ i, (rows i).length)
    (long : 30*p*h ≤ ∑ i, (rows i).length)
    (volume : 30 * (h+1) * 60^3 * n^3 * p^2 ≤ (∑ i, (rows i).length)^4) :
    ∃ kept, (∀ i, List.Sublist (kept i) (rows i)) ∧
      19*(∑ i, (rows i).length) ≤ 30*(∑ i, (kept i).length) ∧ NoCycle kept h := by
  let M := ∑ i, (rows i).length
  let D := M/(30*n)
  let L := M/(30*p)
  have tall : 30*n ≤ M := (Nat.le_mul_of_pos_right _ (by omega : 0 < h+1)).trans dense
  have wide : 30*p ≤ M := (Nat.le_mul_of_pos_right _ (by omega : 0 < h)).trans long
  have six : HalfBridgeFree (Before rows) 6 := fun _ size => free (size.trans (by omega))
  obtain ⟨mid,part,first,rich⟩ := Harbor.clip ss six (D+1+h+1)
  have nd (i) := (part i).nodup (ss i)
  have small : 30*(far mid h (D+h) L).card ≤ M :=
    quartic (h := h) hn hp tall wide volume (by simpa only [Fintype.card_fin] using count_half ss part large free rich L)
  obtain ⟨E,cost,near⟩ := loss mid h (D+h) L
  rw [Fintype.card_fin] at cost first
  let kept := erasePieceIncidences mid E
  have sub := erasePieceIncidences_sublist mid E
  refine ⟨kept,fun i => (sub i).trans (part i),?_,?_⟩
  · have paid : (∑ i, (mid i).length) ≤ (∑ i, (kept i).length) + E.card :=
      (erasePieceIncidences_mass_add_loss nd univ E).symm.trans_le
        (Nat.add_le_add le_rfl (card_le_card inter_subset_right))
    have a : 30*(p*L) ≤ M := by rw [← mul_assoc]; exact Nat.mul_div_le ..
    have b : 30*(n*D) ≤ M := by rw [← mul_assoc]; exact Nat.mul_div_le ..
    rw [show p*(L+h) = p*L+p*h by ring,show n*(D+h+h+1) = n*D+2*(n*h)+n by ring] at cost
    rw [show n*(2*(D+1+h+1)+1) = 2*(n*D)+2*(n*(h+2))+n by ring] at first
    rw [mul_assoc] at dense long
    rw [mul_add n h 1] at dense
    rw [mul_add n h 2] at first
    have enough := Nat.mul_le_mul_left n large
    omega
  intro i x y a step ret simple off len
  obtain ⟨j,u,v,b,edge,walk,eq,distinct,_,early⟩ :=
    latest (show Route kept x x (i::a) from .cons step ret)
      (List.nodup_cons.mpr ⟨off,simple⟩) (by simp)
  rw [List.length_cons] at eq
  exact near j u v b (mem_erasePieceIncidences.mp edge.2.1).2
    (listBefore_of_sublist (nd j) (sub j) edge) (walk.lift nd sub) distinct early (by omega)

end OnlineReachabilityPreservers.Detour.Crown
