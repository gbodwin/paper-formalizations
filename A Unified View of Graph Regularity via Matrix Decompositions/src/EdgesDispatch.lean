import DirectTime
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Cost
open Calibrated GraphRegularity.Dynamic
variable {V : Type} [Fintype V] {A : Mat V} {ε : ℝ}

theorem intervalCut (hn : ∀ p, 0 ≤ A p) (hs : ∀ p, A p.swap = A p) (S : Finset V) :
    0 ≤ Dynamic.score A S ∧ Dynamic.score A S ≤ m A := by
  let f := fun p => if inside (cutOf S) p then A p else 0
  have lo : 0 ≤ ∑ p, f p := sum_nonneg fun p _ => by unfold f; split; exact hn p; exact le_rfl
  have g : (∑ p, f p) + (∑ p : V × V, f p.swap) ≤ total A := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro p _
    unfold f
    rw [hs]
    by_cases h : p.1 ∈ S <;> by_cases k : p.2 ∈ S <;> simp [inside,cutOf,h,k,hn p]
  rw [show (∑ p : V × V, f p.swap) = ∑ p, f p from Equiv.sum_comp (Equiv.prodComm V V) f] at g
  exact ⟨lo,show (∑ p, f p) ≤ total A / 2 by linarith⟩

/-- Every fixed half-side works at either boundary, with no ordinary queries.
In particular, V can be empty. -/
theorem shortcut (hn : ∀ p, 0 ≤ A p) (hs : ∀ p, A p.swap = A p)
    (h : m A = 0 ∨ 1 ≤ ε) {D : Finset V} (hd : bis V D.card) :
    Ratio.schemes A ε (ε*m A) (fun _ _ => D) := by
  have g := intervalCut hn hs
  have big : m A ≤ ε*m A := by
    rcases h with h|h
    · rw [h,mul_zero]
    · exact le_mul_of_one_le_left ((g D).1.trans (g D).2) h
  have add (ok : ℕ → Prop) (b : Bool) (hD : ok D.card) :
      Ratio.additive A (ε*m A) (fun _ _ => D) ok b := by
    refine ⟨hD,fun S _ => ?_⟩
    cases b <;> simp only [signed,Bool.false_eq_true,↓reduceIte] <;>
      linarith only [(g D).1,(g D).2,(g S).1,(g S).2,big]
  have rel (ok : ℕ → Prop) :
      Ratio.relative A ε (fun _ _ => D) ok := by
    intro S _
    apply le_trans _ (g D).1
    rcases h with h|h
    · have z : Dynamic.score A S = 0 := le_antisymm ((g S).2.trans_eq h) (g S).1
      rw [z,mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (g S).1
  exact ⟨add free true trivial,add _ true hd,add _ false hd,rel _,rel _⟩

theorem halfExists (V : Type) [Fintype V] : ∃ D : Finset V, bis V D.card := by
  obtain ⟨D,_,h⟩ := exists_subset_card_eq
    (show Fintype.card V / 2 ≤ (univ : Finset V).card by rw [card_univ]; omega)
  exact ⟨D,h⟩

theorem weakWork [Nonempty V] (G : Graph V) (Q : Mat V → Cut V) (η : ℝ) (k T U : ℕ) :
    let n := Fintype.card V
    let rounds := if k < n then k else 0
    T*(rounds * Block.ops n 1) + U * Uniform.requests G Q false η k ≤
      T*(n * Block.ops n 1) + U*n := by
  intro n rounds
  have h : rounds ≤ n := by unfold rounds; split <;> omega
  exact Nat.add_le_add (Nat.mul_le_mul_left T (Nat.mul_le_mul_right _ h))
    (Nat.mul_le_mul_left U (Uniform.requests_bound G Q false k η))

end GraphRegularity.Cost
