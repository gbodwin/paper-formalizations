import Spanning.LevelRankLaw
import Spanning.Scales

namespace Spanning.Levels
open Finset
variable {J A : Type} [Fintype J] [DecidableEq J] [DecidableEq A]
  {m b : ℕ}

theorem coordinate_error (S : Finset A) (f : A → Prop) [DecidablePred f]
    (h : m*(S.filter f).card ≤ b*S.card) :
    let E := Fintype.piFinset fun _ : J => S
    m*(E.filter fun x => ∃ i, f (x i)).card ≤ Fintype.card J*(b*E.card) := by
  intro E
  apply le_trans _ (Color.simultaneous (fun _ : J => S) (fun _ => S.filter f) (fun _ => h))
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  obtain ⟨mem,i,hi⟩ := mem_filter.mp hx
  refine mem_biUnion.mpr ⟨i,mem_univ _,Fintype.mem_piFinset.mpr ?_⟩
  intro y
  by_cases e : y = i
  · subst y; rw [ite_eq_left rfl]; exact mem_filter.mpr ⟨Fintype.mem_piFinset.mp mem i,hi⟩
  · rw [ite_eq_right e]; exact Fintype.mem_piFinset.mp mem y

def boundary {n k : ℕ} (p : ℕ) (x : Grid n k) := ∃ i v, x i v = p

theorem grid_error (p n k M : ℕ) :
    M*((inputGrid n k M).filter fun x => ∃ i v, x i v = p).card ≤
      k*n*(inputGrid n k M).card := by
  classical
  have h : M*((range M).filter fun x => x = p).card ≤ 1*(range M).card := by
    have c : ((range M).filter fun x => x = p) ⊆ {p} :=
      fun _ e => mem_singleton.mpr (mem_filter.mp e).2
    apply le_trans (Nat.mul_le_mul_left _ (card_le_card c))
    simp
  have a := coordinate_error (J := Vertex n) (range M) (fun x => x = p) h
  dsimp only at a
  rw [Fintype.card_fin,one_mul] at a
  have q := coordinate_error (J := Fin k) (m := M) (b := n) (Fintype.piFinset fun _ : Vertex n => range M)
    (fun x => ∃ v, x v = p) (by
      apply le_trans _ a
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro x hx
      simp only [mem_filter] at hx ⊢
      exact hx)
  dsimp only at q
  rw [Fintype.card_fin,← mul_assoc] at q
  apply le_trans _ q
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  simp only [mem_filter] at hx ⊢
  exact hx


end Spanning.Levels
