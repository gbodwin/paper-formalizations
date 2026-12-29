import Spanning.DriftStep

namespace Spanning.Out.Drift
open Finset Classical
variable {n : ℕ}

def shift (r : ℕ) (b : Vertex n → ℕ) (v : Vertex n) := r + b v

theorem shift_step (r : ℕ) (b : Vertex n → ℕ) (v : Vertex n) :
    shift r (step b v) = step (shift r b) v := by
  funext u
  by_cases e : u = v <;> simp [shift,step,e,Nat.add_assoc]

theorem sum_step (b : Vertex n → ℕ) (v : Vertex n) :
    (∑ u, step b v u) = (∑ u, b u) + 1 := by
  rw [← add_sum_erase _ _ (mem_univ v),← add_sum_erase _ b (mem_univ v)]
  have e : (∑ u ∈ univ.erase v, step b v u) = ∑ u ∈ univ.erase v, b u :=
    sum_congr rfl fun i hi => by rw [step,Function.update_of_ne (mem_erase.mp hi).1]
  rw [e,step,Function.update_self,add_right_comm]

noncomputable def mass (G : Graph (Vertex n)) (r : ℕ) :=
  ∑ x ∈ pool G r, pot G (unionRows x)

theorem rounds (G : Graph (Vertex n)) (r : ℕ) (b : Vertex n → ℕ) :
    (pool G r).card * (∑ x ∈ law G (shift r b), energy G b x) ≤
    (law G (shift r b)).card * mass G r := by
  generalize hm : (∑ u, b u) = m
  induction m using Nat.strong_induction_on generalizing b with
  | h m ih =>
    by_cases z : ∀ v, b v = 0
    · have e : b = fun _ => 0 := funext z
      subst b
      simp [shift,law,pool,energy,fee,mass]
    push Not at z
    obtain ⟨v,hv⟩ := z
    let c := Function.update b v (b v-1)
    have u : step c v = b := by
      funext i
      by_cases f : i = v
      · subst i
        simp only [step,c,Function.update_self]
        omega
      · simp [step,c,f]
    have sm := sum_step c v
    rw [u,hm] at sm
    have a := ih (∑ i, c i) (by omega) c rfl
    have d := step_mean G (shift r c) c v
    rw [← shift_step,u] at d
    apply Nat.le_of_mul_le_mul_left _ (live G (shift r c))
    linarith only [Nat.mul_le_mul_left (pool G r).card d,
      Nat.mul_le_mul_left (law G (shift r b)).card a]

theorem gain (I : Input n) (r t : ℕ) :
    (pool I.graph r).card * (t * total I (r+t)) ≤
    (pool I.graph (r+t)).card * mass I.graph r := by
  apply le_trans _ (rounds I.graph r (fun _ => t))
  apply Nat.mul_le_mul_left
  rw [total,mul_sum]
  apply sum_le_sum
  intro x _
  apply (Nat.mul_le_mul_left t (cover I.graph (unionRows x) I.simple)).trans
  rw [mul_sum]
  exact Nat.le_add_left _ _

end Spanning.Out.Drift
