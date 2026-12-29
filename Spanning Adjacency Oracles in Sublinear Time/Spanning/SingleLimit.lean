import Spanning.SingleLoss

namespace Spanning.Memory.Single
open Sampling Sampling.Machine Random Bounds CPU Register Finset
variable {n L R b f : ℕ} {I : Input n} {M : Machine n} {a : Live (Vertex n)}
  {H : RAM.Heap} {B : Banks n L} {s : State (Vertex n)}

theorem square_exp (j : ℕ) (ge : 6 ≤ j) : (j+1)^2 ≤ 2^j := by
  induction j,ge using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith

theorem precision {j k : ℕ} (hk : 0 < k) (hj : 42*k ≤ j) :
    ((depth j : ℚ)+1)/2^j ≤ 1/(k:ℚ) := by
  have kp : 0 < (k:ℚ) := by exact_mod_cast hk
  rw [div_le_div_iff₀ (by positivity) kp,one_mul]
  have p : (depth j+1)*k ≤ 2^j := by
    calc
      _ ≤ (42*(j+1))*k := Nat.mul_le_mul_right _ (by unfold depth budget; omega)
      _ = (j+1)*(42*k) := by ring
      _ ≤ (j+1)*(j+1) := Nat.mul_le_mul_left _ (by omega)
      _ = (j+1)^2 := (sq _).symm
      _ ≤ _ := square_exp j (by omega)
  exact_mod_cast p

/-- The output measures converge uniformly over all tests valued in
[0,1]. The test that is identically one detects exhaustion. -/
theorem uniform_limit (h : Limits n L R) (z : Safe a H b L f) (stage : b < L)
    (r : Register.Represents a.index B) (m : Models a M.store) (v : Machine.Valid M I s b)
    (live : (State.pool I.graph s b).Nonempty)
    (k : ℕ) (hk : 0 < k) (j : ℕ) (hj : 42*k ≤ j)
    (g : Edge n → ℚ) (unit : ∀ e, 0 ≤ g e ∧ g e ≤ 1) :
    let E := State.pool I.graph s b
    let p := (∑ e ∈ E, g e)/(E.card:ℚ)
    let q := average (fun x : Coins j L => successValue g (run B a I b j x).1)
    p-1/(k:ℚ) ≤ q ∧ q ≤ p+1/(k:ℚ) := by
  refine interval live (fun x : Coins j L => (run B a I b j x).1) _ ?_ g unit
  intro G nn bad
  simp only [run_eq h z stage r,outcome m]
  exact (source_law v h.basic.2.2.1 live j G nn bad).trans (add_le_add le_rfl (precision hk hj))

end Spanning.Memory.Single
