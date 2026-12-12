import OnlineReachabilityPreservers.InteriorCount

/-! The loss budget leaves four sevenths of the original incidences,
enough for the frozen-average construction. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Interior
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M h : ℕ}

theorem quartic {B : ℕ} (hn : 0 < n) (hp : 0 < p)
    (dense : 80*n ≤ M) (long : 8*p ≤ M)
    (volume : 160000 * (h-1) * n^3 * p^2 ≤ M^4)
    (counted : B * (M/(20*n)) * (M/(8*p)) * (M/(20*n)) ≤ (h-1)*(n*p)) :
    16*B ≤ M := by
  let D := M/(20*n)
  let L := M/(8*p)
  have d : M ≤ 25*n*D := by
    have k : 4 ≤ D := (Nat.le_div_iff_mul_le (by omega : 0 < 20*n)).mpr (by omega)
    have pay := Nat.mul_le_mul_left (5*n) k
    have raw : M < 20*n*(D+1) := Nat.lt_mul_div_succ _ (by omega)
    rw [show 25*n*D = 20*n*D + 5*n*D by ring]
    rw [mul_add,mul_one] at raw
    omega
  have l : M ≤ 16*p*L := by
    simpa only [← mul_assoc,show 2*8 = 16 by decide] using Fork.twice (by omega : 0 < 8*p) long
  have pos : 0 < M := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < M*M*M by positivity)
  calc
    _ ≤ 16*B*((25*n*D)*(16*p*L)*(25*n*D)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul d l) d)
    _ = 160000*n^2*p*(B*D*L*D) := by ring
    _ ≤ 160000*n^2*p*((h-1)*(n*p)) := Nat.mul_le_mul_left _ counted
    _ = 160000 * (h-1) * n^3 * p^2 := by ring
    _ ≤ M^4 := volume
    _ = _ := by ring

theorem purge (rows : Fin p → List (Fin n))
    (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h)
    (free : HalfBridgeFree (Before rows) (h+4))
    (hn : 0 < n) (hp : 0 < p) (dense : 11*n*(h+6) ≤ ∑ i, (rows i).length)
    (long : 8*p ≤ ∑ i, (rows i).length)
    (volume : 160000 * (h-1) * n^3 * p^2 ≤ (∑ i, (rows i).length)^4) :
    ∃ kept, (∀ i, List.Sublist (kept i) (rows i)) ∧
      4*(∑ i, (rows i).length) ≤ 7*(∑ i, (kept i).length) ∧ NoCycle kept h := by
  let M := ∑ i, (rows i).length
  let D := M/(20*n)
  let L := M/(8*p)
  have tall : 80*n ≤ M := by
    have := Nat.mul_le_mul_left (11*n) (show 8 ≤ h+6 by omega)
    omega
  have six : HalfBridgeFree (Before rows) 6 := fun _ size => free (size.trans (by omega))
  obtain ⟨mid,part,first,rich⟩ := Harbor.clip ss six (D+2)
  have nd (i) := (part i).nodup (ss i)
  have small : 16*(far mid h D L).card ≤ M :=
    quartic (h := h) hn hp tall long volume (by simpa only [Fintype.card_fin] using count_half ss part large free rich L)
  obtain ⟨E,cost,near⟩ := loss mid h D L
  rw [Fintype.card_fin] at cost first
  let kept := erasePieceIncidences mid E
  let sub := erasePieceIncidences_sublist mid E
  refine ⟨kept,fun i => (sub i).trans (part i),?_,?_⟩
  · have paid : (∑ i, (mid i).length) ≤ (∑ i, (kept i).length) + E.card :=
      (erasePieceIncidences_mass_add_loss nd univ E).symm.trans_le
        (Nat.add_le_add le_rfl (card_le_card inter_subset_right))
    have a : 8*(p*L) ≤ M := by rw [← mul_assoc]; exact Nat.mul_div_le ..
    have b : 20*(n*D) ≤ M := by rw [← mul_assoc]; exact Nat.mul_div_le ..
    rw [show n*(D+h+1) = n*D+n*h+n by ring] at cost
    rw [show n*(2*(D+2)+1) = 2*(n*D)+5*n by ring] at first
    rw [show 11*n*(h+6) = 11*(n*h)+66*n by ring] at dense
    omega
  intro i x y a step ret simple off len
  obtain ⟨j,u,v,b,edge,walk,eq,distinct,_,early⟩ :=
    latest (show Route kept x x (i::a) from .cons step ret)
      (List.nodup_cons.mpr ⟨off,simple⟩) (by simp)
  rw [List.length_cons] at eq
  exact near j u v b (mem_erasePieceIncidences.mp edge.2.1).2
    (listBefore_of_sublist (nd j) (sub j) edge) (walk.lift nd sub) distinct early (by omega)

end OnlineReachabilityPreservers.Detour.Interior
