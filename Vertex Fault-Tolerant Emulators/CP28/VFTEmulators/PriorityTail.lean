import VFTEmulators.PriorityLaw
namespace VFTEmulators.Online.Priority
open Finset Node Job _root_.VFTEmulators.Online.Min
noncomputable section

/-- The global random order does not give a high-probability bound even on
one connected graph. Count without conditioning on the path history. -/
theorem uniform_tail {q A : ℕ} (hq : 2 ≤ q) (small : A ≤ q^3) :
    let m := branches q
    let n := Fintype.card (Node m)
    let d := 2*q
    let N := Fintype.card (Experiment m d)
    let B := (failures m d A).card
    n = 4*q^3 ∧ d^3 = 2*n ∧ 0 < N ∧
    (∀ π : Order m, ∀ c : Tape m d, actual π c) ∧
    (d^2 - 2)*N ≤ 2*d^2*B ∧ 2*B ≤ N := by
  obtain ⟨sz,ds,_,tail⟩ := lemma_2_3_failure hq
  refine ⟨sz,ds,experiment_pos _ (by omega),realized,?_⟩
  exact bounds ((Nat.mul_le_mul_left _ (card_le_card
    (Subset.trans Min.sub (obey_mono small)))).trans tail)

/-- For each fixed logarithmic loss, the failure probability gets arbitrarily
close to one half along arbitrarily large legal inputs. -/
theorem uniform_failure (C L M : ℕ) :
    ∃ q : ℕ, 2 ≤ q ∧ M ≤ q ∧
      let m := branches q
      let n := Fintype.card (Node m)
      let d := 2*q
      let N := Fintype.card (Experiment m d)
      let B := (failures m d (C * (Nat.clog 2 n)^L * 2 * d^2)).card
      n = 4*q^3 ∧ d^3 = 2*n ∧ 0 < N ∧
      (∀ π : Order m, ∀ c : Tape m d, actual π c) ∧
      M*N < (M+1)*(2*B) ∧ 2*B ≤ N := by
  obtain ⟨q,hq,big,small⟩ := scales C L M
  have size := (Online.scale_exact hq).1
  rw [← size] at small
  obtain ⟨sz,ds,pos,leg,low,high⟩ := uniform_tail hq small
  refine ⟨q,hq,big,sz,ds,pos,leg,?_,high⟩
  let N := Fintype.card (Experiment (branches q) (2*q))
  let B := (failures (branches q) (2*q)
    (C*(Nat.clog 2 (Fintype.card (Node (branches q))))^L * 2 * (2*q)^2)).card
  let D := (2*q)^2
  have large : 2*(M+1) < D := by unfold D; nlinarith
  have e : 2 ≤ D := by omega
  have h : D*M < (M+1)*(D-2) := by
    rw [Nat.mul_sub,add_mul,one_mul,mul_comm D M]
    omega
  change M*N < (M+1)*(2*B)
  apply Nat.lt_of_mul_lt_mul_left (a := D)
  calc
    _ = (D*M)*N := by ring
    _ < ((M+1)*(D-2))*N := Nat.mul_lt_mul_of_pos_right h pos
    _ ≤ _ := by
      rw [mul_assoc]
      have t := Nat.mul_le_mul_left (M+1) low
      exact t.trans_eq (by unfold D B; ring)

end
end VFTEmulators.Online.Priority
