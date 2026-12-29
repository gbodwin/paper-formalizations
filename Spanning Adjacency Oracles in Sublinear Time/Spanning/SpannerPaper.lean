import Spanning.StageScalar
import Spanning.FairChance

namespace Spanning.Stage.Start
open Multi Analysis Scan Scales Finset
variable {n : ℕ}

theorem rare_chance {T : Type} [Fintype T] {P : T → Prop} {c : ℕ}
    (ht : 0 < Fintype.card T) (hn : 1 ≤ n) (h : rare (n^c) P) :
    1-1/(n:ℝ)^c ≤ chance P := by
  classical
  unfold rare at h
  rw [mul_comm] at h
  refine high_chance P (fun z => ¬ P z) (fun _ u => u) hn ht ?_
  have e : (fun x : T => Classical.propDecidable (¬P x)) =
      (fun x : T => (inferInstance : Decidable (¬P x))) := Subsingleton.elim _ _
  rw [e]
  exact h

structure Instance (n : ℕ) where
  I : Input n
  hn : 2 ≤ n
  m : Mode

abbrev Tape (a : Instance n) := Seeds a.I a.m (base a.m n)

def Good (t e : ℕ → ℕ) (a : Instance n) (z : Tape a) :=
  ∀ old : ℕ → Bool,
    let q := scalarLoop a.I a.hn a.m (base a.m n) z old
    let H := response a.m a.I q.val
    (q.steps:ℝ) ≤ (t n:ℝ)*n*root n 2 ∧ Spanner a.I.graph H a.m.stretch ∧
      (H.card:ℝ) ≤ (e n:ℝ)*n*root n (degreePower a.m)

theorem high_spanners :
    ∃ t e, Poly t ∧ Poly e ∧ Poly queryCost ∧
      (∀ n, ∀ a : Instance n, ∃ b : ℕ, (b:ℝ) ≤ (t n:ℝ)*n*root n 2 ∧
        Fintype.card (Tape a) = 2^b ∧ ∀ (z : Tape a) old,
          adaptive a.I a.m (scalarLoop a.I a.hn a.m (base a.m n) z old).val) ∧
      High (A := Instance) (fun _ a => chance (Good t e a)) := by
  obtain ⟨t,e,p,q,v,h⟩ := scalar_spanners
  refine ⟨t,e,p,q,v,fun n a => ?_,92,2,by decide,le_rfl,fun n hn a => ?_⟩
  · obtain ⟨b,cost,card,u,_⟩ := h n a.I a.hn a.m
    exact ⟨b,cost,card,u⟩
  · obtain ⟨b,_,card,_,u⟩ := h n a.I a.hn a.m
    have pos : 0 < Fintype.card (Tape a) := by unfold Tape; rw [card]; positivity
    exact rare_chance pos (by omega : 1 ≤ n) u

end Spanning.Stage.Start
