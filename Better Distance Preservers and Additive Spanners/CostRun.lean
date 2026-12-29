import Rounds
namespace Better.Greedy
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    {π : Table G} {P : Arcs V} {k r a p : ℕ}

theorem Run.correct (h : Run π k P H r a) :
    Exact G H P ∧ r*k^2 ≤ P.card ∧ a ≤ 2*(r*k^2) := by
  induction h with
  | stop small => exact ⟨rest_exact _ _,by simp,by simp⟩
  | @next P H r a active b es order _ ih =>
    obtain ⟨⟨inc,exactH⟩,rounds,tasks⟩ := ih
    obtain ⟨inc',exactB⟩ := (b.bought order).1
    have le := sup_le inc inc'
    refine ⟨⟨le,?_⟩,?_,?_⟩
    · intro p hp
      refine le_antisymm ?_ (SimpleGraph.edist_anti le)
      by_cases m : p ∈ b.Q
      · exact (SimpleGraph.edist_anti le_sup_right).trans (exactB p m).le
      exact (SimpleGraph.edist_anti le_sup_left).trans (exactH p (mem_sdiff.mpr ⟨hp,m⟩)).le
    · rw [Nat.add_mul,one_mul]
      exact (Nat.add_le_add rounds b.sq.symm.le).trans (card_sdiff_add_card_eq_card b.sub).le
    · rw [Nat.add_mul,one_mul,Nat.mul_add 2]
      exact Nat.add_le_add tasks b.count

/-- General accounting before optimizing k. A single cap t on each
batch gives the sum of the leftover and r local costs. -/
theorem Run.sum (h : Run π k P H r a) {t : ℕ}
    (cap : ∀ m : ℕ, m^2 ≤ Fintype.card V*(10*k^3+m) → m ≤ t) :
    H.edgeSet.ncard ≤ 4 * Fintype.card V * k + r*t := by
  induction h with
  | stop small => simpa using small
  | @next P H r a active b es order _ ih =>
    rw [SimpleGraph.edgeSet_sup,Nat.add_mul,one_mul,← Nat.add_assoc]
    exact Set.ncard_union_le _ _ |>.trans (Nat.add_le_add ih (cap _ (b.bought order).2))

theorem Run.charge (h : Run π k P H r a) (pa : p ≤ k^3) (pb : p^2 ≤ Fintype.card V*k^3) :
    p*H.edgeSet.ncard ≤ p*(4*Fintype.card V*k)+5*Fintype.card V*k*P.card := by
  induction h with
  | stop small => exact (Nat.mul_le_mul_left p small).trans (Nat.le_add_right _ _)
  | @next P H r a active b es order _ ih =>
    have bill : p*(b.buy es).edgeSet.ncard ≤ 5*Fintype.card V*k*b.Q.card := by
      rw [b.sq]
      exact (payment pa pb (b.bought order).2).trans (by ring_nf;exact le_rfl)
    rw [SimpleGraph.edgeSet_sup]
    apply (Nat.mul_le_mul_left p (Set.ncard_union_le _ _)).trans
    rw [Nat.mul_add]
    exact (Nat.add_le_add ih bill).trans (by
      rw [Nat.add_assoc,← Nat.mul_add,card_sdiff_add_card_eq_card b.sub])
end Better.Greedy
