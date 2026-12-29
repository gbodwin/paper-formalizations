import Spanning.FairChance
import Spanning.ClientLocal

namespace Spanning.Total.Uniform
open Random Scales Finset Memory
variable {n : ℕ}

structure Instance (n : ℕ) where
  input : Input n
  ε : ℝ
  pos : 0 < ε
  small : ε < 1

noncomputable def counter (a : Instance n) :=
  State.factor (Sampling.Machine.resolution a.ε n) (Nat.clog 2 n)

abbrev Tape (a : Instance n) := Port.Tape n (Nat.clog 2 n) (counter a)
abbrev Run (n : ℕ) := Σ a : Instance n, Tape a

def Success (a : Instance n) (z : Tape a) : Prop :=
  let I := a.input
  let s := (build (counter a) z I).val
  Reliable I s ∧ ((robust I s).card:ℝ) ≤ (1+a.ε)*n

theorem high_success :
    High (A := Instance) (fun _ a => chance (Success a)) := by
  classical
  refine ⟨95,2,by decide,le_rfl,fun n hn a => ?_⟩
  obtain ⟨_,count,_,u⟩ := guarded_upper.2.2 n a.ε a.pos a.small
  have positive : 0 < Fintype.card (Tape a) := by
    change 0 < Fintype.card (Port.Tape n (Nat.clog 2 n) (counter a))
    unfold counter
    rw [count]
    positivity
  refine high_chance _ _ ?_ (by omega : 1 ≤ n) positive (u a.input).2
  intro z b
  exact lt_of_not_ge (fun h => b ⟨((u a.input).1 z).1,h⟩)

theorem soft_run :
    Soft (A := Run) (fun _ x => ((build (counter x.1) x.2 x.1.input).steps:ℝ))
      (fun n x => (n:ℝ)/x.1.ε) := by
  apply soft_of_poly soft_rate_poly
  intro n _ x
  obtain ⟨a,z⟩ := x
  have p := a.pos
  have u := ((guarded_upper.2.2 n a.ε p a.small).2.2.2 a.input).1 z
  refine ⟨by positivity,div_nonneg (by positivity) p.le,?_⟩
  rw [← mul_div_assoc]
  exact u.2

theorem soft_random :
    Soft (A := Instance) (fun n a => (bits n (Nat.clog 2 n) (counter a):ℝ))
      (fun n a => (n:ℝ)/a.ε) := by
  apply soft_of_poly soft_rate_poly
  intro n _ a
  refine ⟨by positivity,div_nonneg (by positivity) a.pos.le,?_⟩
  rw [← mul_div_assoc]
  exact (guarded_upper.2.2 n a.ε a.pos a.small).2.2.1

theorem soft_local :
    Soft (A := Instance) (fun n a => (CPU.queryLimit n (Nat.clog 2 n) (counter a):ℝ))
      (fun n a => (n:ℝ)/a.ε) := by
  apply soft_of_poly soft_rate_poly
  intro n hn a
  refine ⟨by positivity,div_nonneg (by positivity) a.pos.le,?_⟩
  rw [← mul_div_assoc]
  exact (guarded_lca hn a.pos a.small).2.1

end Spanning.Total.Uniform
