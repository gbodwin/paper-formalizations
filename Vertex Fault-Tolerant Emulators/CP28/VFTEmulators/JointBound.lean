import VFTEmulators.JointAll
import VFTEmulators.JointSize
namespace VFTEmulators.Bern
open Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 800000

variable {α : Type} [DecidableEq α] {S : Finset α} {p a b : ℝ}
theorem together (hp : 0 ≤ p) (lp : p ≤ 1)
    {P Q R : Finset α → Prop} (x : 1-a ≤ prob S p P) (y : 1-b ≤ prob S p Q)
    (win : ∀ A, P A → Q A → R A) : 1-a-b ≤ prob S p R := by
  have h : prob S p P + prob S p Q ≤ prob S p R + prob S p (fun _ => True) := by
    unfold prob;rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro A _
    have w := nonneg S A hp lp
    by_cases u : P A <;> by_cases v : Q A
    · simp [u,v,win A u v]
    all_goals by_cases e : R A <;> simp [u,v,e] <;> linarith
  rw [total] at h
  linarith only [x,y,h]

variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V} {N : V → Finset V}
  {x y : V} {F : Finset V} {d f : ℕ} {four : Bool}
local notation "n₀" => Fintype.card V

def joint (G : Graph V) (N : V → Finset V) (four : Bool) (f d : ℕ) (A : Graph V) :=
  Additive G (output N A) f (slack four) ∧
    ((output N A).card:ℝ) ≤ 30*d*n₀*Real.log n₀

theorem jointBound (ok : Legal G d N) (hn : 2 ≤ n₀) (hf : 1 ≤ f) (h : scaleOK four n₀ f d) :
    1-1/(n₀:ℝ)-1/(n₀:ℝ)^2 ≤ prob (coins V) (chance four n₀ d) (joint G N four f d) := by
  have hd : 1 ≤ d := by
    by_contra! z
    have g : d = 0 := by omega
    have k : 0 < n₀*f := by positivity
    cases four <;> simp [scaleOK,g] at h <;> omega
  apply together (le_min zero_le_one (rawPos four d hn)) (min_le_left ..)
    (simultaneous ok hn hf h) (sizeTail four hn hd)
  intro A good small
  refine ⟨good,?_⟩
  have a : ((output N A).card:ℝ) ≤ (n₀:ℝ)*d+A.card := by exact_mod_cast edges ok A
  linarith only [a,small,mul_le_mul_of_nonneg_right (logHalf hn)
    (show 0 ≤ (n₀:ℝ)*d by positivity)]

end
end VFTEmulators.Bern
