import Spanning.Padding
import Mathlib.Data.Fin.Tuple.Basic

namespace Spanning.Random
open Finset
variable {A : Type} {j w d : ℕ}

abbrev Seed (j w d : ℕ) := Fin d → Rect j w

def choose (m : ℕ) (x : Rect j w) : Option ℕ :=
  let b := Nat.clog 2 m
  if h : b ≤ w then
    (select m (trim h x)).map (number b)
  else none

theorem choose_mean (m : ℕ) (le : m ≤ 2^w) (f : ℕ → ℚ) :
    average (fun x : Rect j w => ((choose m x).map f).getD 1) = fairMean m j f := by
  let b := Nat.clog 2 m
  have h : b ≤ w := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr le
  apply Eq.trans _ ((average_trim h (score b m j f)).trans _)
  · apply average_congr
    intro x
    rw [choose,dite_eq_left h,score]
    cases select m (trim h x) <;> rfl
  · simp only [average,Rect,Block,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    rfl

theorem chosen_lt {m i : ℕ} {x : Rect j w} (h : choose m x = some i) : i < m := by
  simp only [choose] at h
  split at h
  · obtain ⟨a,eq,rfl⟩ := Option.map_eq_some_iff.mp h
    exact (mem_filter.mp (select_some eq)).2
  · contradiction

def fixed : {d : ℕ} → Seed j w d → Code A → Option A
| _, _, .stop x => x
| 0, _, .ask _ _ _ => none
| _+1, a, .ask m _ f =>
  (choose m (a 0)).bind fun i => fixed (fun k => a k.succ) (f i)

theorem head_mean (f : Seed j w (d+1) → ℚ) :
    average f = average (fun x : Rect j w =>
      average (fun a : Seed j w d => f (Fin.cons x a))) := by
  let e := Fin.consEquiv (n := d) (fun _ => Rect j w)
  exact (average_equiv e f).symm.trans (average_pair _)

theorem fixed_law (j : ℕ) (cost : Option A → ℚ) (bad : cost none = 1)
    {p : Code A} (h : Program.budget w p d) :
    average (fun a : Seed j w d => cost (fixed a p)) = Program.compiled cost j p := by
  induction p generalizing d with
  | stop x => simp only [fixed,Program.compiled,average_const]
  | ask m pos f ih =>
    cases d with
    | zero => exact False.elim h
    | succ d =>
      rw [Program.budget] at h
      rw [head_mean,Program.compiled,← choose_mean m h.1]
      apply average_congr
      intro x
      simp only [fixed,Fin.cons_zero,Fin.cons_succ]
      cases eq : choose m x with
      | none => exact (average_const (A := Seed j w d) (cost none)).trans bad
      | some i => exact ih i (h.2 i (chosen_lt eq))

end Spanning.Random
