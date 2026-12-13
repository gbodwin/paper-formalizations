import OnlineReachabilityPreservers.ReturnCover

/-! The loss budget leaves four sevenths of the original incidences,
enough for the frozen-average construction. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Interior
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M h : ℕ}

/-- The exact integer test, retaining the floor operations in the argument. -/
def Affordable (n p M h W F Q : ℕ) : Prop :=
  let D := M/(20*n)
  let L := M/(8*p)
  16 * (W * ((h-1)*p) + F * (D*L*D)) ≤ M * (Q * (D*L*D))

theorem purge_of_cover (rows : Fin p → List (Fin n))
    (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h)
    (free : HalfBridgeFree (Before rows) (h+4))
    (hn : 0 < n) (hp : 0 < p) (dense : 11*n*(h+6) ≤ ∑ i, (rows i).length)
    (long : 8*p ≤ ∑ i, (rows i).length)
    {w : Fin n → ℕ} {fee : Fin p × Fin n → ℕ} {quota : ℕ} (pos : 0 < quota)
    {A : Finset (Fin p × Fin n)} (cov : Covers rows h A w fee quota)
    (budget : Affordable n p (∑ i, (rows i).length) h (∑ x, w x) ((∑ t, fee t) + A.card * quota) quota) :
    ∃ kept, (∀ i, List.Sublist (kept i) (rows i)) ∧
      4*(∑ i, (rows i).length) ≤ 7*(∑ i, (kept i).length) ∧ NoCycle kept h := by
  let M := ∑ i, (rows i).length
  let D := M/(20*n)
  let L := M/(8*p)
  have tall : 80*n ≤ M := by
    have := Nat.mul_le_mul_left (11*n) (show 8 ≤ h+6 by omega)
    omega
  have six : HalfBridgeFree (Before rows) 6 := fun _ size => free (size.trans (by omega))
  obtain ⟨pre,before,first,pool⟩ := Harbor.clip ss six (D+2)
  let mid := erasePieceIncidences pre A
  have part i := (erasePieceIncidences_sublist pre A i).trans (before i)
  have avoid (i v) (m : v ∈ mid i) := (mem_erasePieceIncidences.mp m).2
  have rich (i v) (m : v ∈ mid i) := pool i v (mem_erasePieceIncidences.mp m).1
  have charged : (∑ i, (pre i).length) ≤ (∑ i, (mid i).length) + A.card :=
    (erasePieceIncidences_mass_add_loss (fun i => (before i).nodup (ss _)) univ A).symm.trans_le
      (Nat.add_le_add le_rfl (card_le_card inter_subset_right))
  have nd (i) := (part i).nodup (ss i)
  have d : 0 < D := Nat.div_pos (by omega) (by omega)
  have l : 0 < L := Nat.div_pos long (by omega)
  have small : 16*((far mid h D L).card + A.card) ≤ M := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < quota * (D*L*D) by positivity)
    rw [mul_assoc 16,← mul_assoc (_ + A.card),add_mul,add_mul]
    apply le_trans _ budget
    rw [add_mul,← add_assoc]
    exact Nat.mul_le_mul_left 16 (Nat.add_le_add (covered ss part large free rich L avoid cov) le_rfl)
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
