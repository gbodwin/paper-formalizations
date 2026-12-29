import Better.RealBounds
import Mathlib.Data.Nat.Sqrt

namespace Better.Balls
open Finset
universe u
variable {V : Type u} [Fintype V] {b E Q K N : ℕ}

/-- Divide requests into batches of at most d. The actual subgraphs
can be united even when their edge sets overlap. -/
theorem partition_pairs (G : SimpleGraph V) (P : Finset (V × V)) (d k : ℕ)
    (size : P.card ≤ d*k) :
    ∃ H ≤ G, (∀ p ∈ P, H.edist p.1 p.2 = G.edist p.1 p.2) ∧
      H.edgeSet.ncard ≤ k*(Fintype.card V + d^2) := by
  classical
  induction k generalizing P with
  | zero =>
    have e : P = ∅ := card_eq_zero.mp (by simpa using size)
    exact ⟨⊥,by simp [e]⟩
  | succ k ih =>
    by_cases sm : P.card ≤ d
    · obtain ⟨H,sub,dist,cost⟩ := small_pairs G P
      exact ⟨H,sub,dist,cost.trans ((Nat.add_le_add_left (Nat.pow_le_pow_left sm _) _).trans
        (Nat.le_mul_of_pos_left _ (by omega)))⟩
    obtain ⟨A,sub,eq⟩ := exists_subset_card_eq (show d ≤ P.card by omega)
    obtain ⟨H,le,dist,cost⟩ := small_pairs G A
    obtain ⟨J,le',dist',cost'⟩ := ih (P \ A) (by
      rw [card_sdiff_of_subset sub,eq]
      rw [Nat.mul_succ] at size
      omega)
    refine ⟨H ⊔ J,sup_le le le',?_,?_⟩
    · intro p hp
      apply le_antisymm _ (SimpleGraph.edist_anti (sup_le le le'))
      by_cases m : p ∈ A
      · exact (SimpleGraph.edist_anti le_sup_left).trans (dist p m).le
      exact (SimpleGraph.edist_anti le_sup_right).trans (dist' p (mem_sdiff.mpr ⟨hp,m⟩)).le
    rw [SimpleGraph.edgeSet_sup,Nat.succ_mul,add_comm (k*_)]
    rw [eq] at cost
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add cost cost')

theorem batch_ce (hb : 0 < b) (limit : Q^3 ≤ b^3*E^2) : Batch.{u} 5 E b Q := by
  intro W inst G P hp _ _
  let m := Fintype.card W
  have p : P.card^2 ≤ m*E^2 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hb 3)
    exact hp.trans ((Nat.mul_le_mul_left m limit).trans (by ring_nf; exact le_rfl))
  let d := m.sqrt+1
  have sm : P.card ≤ d*E := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow]
    exact p.trans (Nat.mul_le_mul_right _ (Nat.lt_succ_sqrt' m).le)
  obtain ⟨H,sub,dist,cost⟩ := partition_pairs G P d E sm
  refine ⟨H,sub,dist,?_⟩
  by_cases pos : 0 < m
  · have l : d^2 ≤ 4*m := by
      have sq := Nat.sqrt_le m
      unfold d
      nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) m.sqrt]
    exact cost.trans ((Nat.mul_le_mul_left _ (Nat.add_le_add_left l m)).trans
      (by unfold m; ring_nf; exact le_rfl))
  have z : Fintype.card W = 0 := Nat.eq_zero_of_not_pos pos
  exact (edge_limit H).trans (by simp [z])

theorem batch_mixed (hb : 0 < b) (limit : Q^3 ≤ b^3*E^3) (cap : Q^2 ≤ E^3) :
    Batch.{u} 72 E b Q := by
  intro W inst G P hp hc _
  have h : P.card^2 ≤ Fintype.card W*E^3 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hb 3)
    exact hp.trans ((Nat.mul_le_mul_left _ limit).trans (by ring_nf; exact le_rfl))
  obtain ⟨H,sub,eq,bound⟩ := Better.theorem_two G P
  refine ⟨H,sub,eq,?_⟩
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  apply bound.trans
  let m := Fintype.card W
  calc
    _ ≤ 36^3*(m^2*(m*E^3)+m^3*E^3) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ h)
        (Nat.mul_le_mul_left _ (hc.trans cap)))
    _ = (36^3*2)*(E*m)^3 := by ring
    _ ≤ 72^3*(E*m)^3 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by unfold m; ring

theorem speed_exists (hb : 0 < b) (hq : 0 < Q) (he : 0 < E)
    (bal : 256*N^2 ≤ (b^3)^3*Q^5*E) :
    ∃ Z : ℕ, 0 < Z ∧ Z^2 ≤ b^3*Q*E ∧ 8*N ≤ b^3*Z*Q^2 := by
  let X := b^3*Q*E
  let Z := X.sqrt
  have xx : 0 < X := by unfold X; positivity
  have p : 0 < Z := Nat.le_sqrt.mpr (by omega)
  have est : X ≤ 4*Z^2 := by
    have h : X < (Z+1)^2 := Nat.lt_succ_sqrt' X
    nlinarith
  refine ⟨Z,p,by rw [sq]; exact Nat.sqrt_le X,?_⟩
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
  calc
    _ = 256*N^2 := by ring
    _ ≤ _ := bal.trans (by convert Nat.mul_le_mul_left (b^6*Q^4) est using 1 <;> (try unfold X) <;> ring)
end Better.Balls
