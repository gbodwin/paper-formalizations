import Directed.FairWork
noncomputable section
namespace Directed.Fair.Code
variable {X : Type}

theorem suffix (n : ℕ) (c : Code X) (u : List Bool) (f : X → ℝ) :
    fair n (fun t => (read (u++t) c).val f) = (read u c).val f := by
  simp only [read_append]
  generalize read u c = d
  induction n generalizing d with
  | zero => rfl
  | succ n ih => rw [fair]; simp only [read,ih,conserve]

def paid (f : X → ℝ) : Code X → ℝ
  | .emit x => f x
  | .fork _ _ _ => 0

def seen (n : ℕ) (c : Code X) (f : X → ℝ) :=
  fair n (fun t => paid f (read t c))

theorem read_ok (t : List Bool) {c : Code X} (h : c.ok) : (read t c).ok := by
  induction t generalizing c with
  | nil => exact h
  | cons b t ih => exact ih (step_ok h b)

theorem bracket {c : Code X} (hc : c.ok) (n : ℕ) {f : X → ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    c.seen n f ≤ c.val f ∧ c.val f ≤ c.seen n f + c.tail n := by
  have eq : fair n (fun t => (read t c).val f) = c.val f := by
    simpa [read] using suffix n c [] f
  rw [← eq,seen,tail,← plus]
  constructor
  · apply monotone
    intro t _
    have a := (range_val (read_ok t hc) hf).1
    cases e : read t c with
    | emit => exact le_rfl
    | fork => rw [e] at a; exact a
  · apply monotone
    intro t _
    have a := (range_val (read_ok t hc) hf).2
    cases e : read t c with
    | emit => simp [val,paid,pending]
    | fork => rw [e] at a; simpa only [paid,pending,zero_add] using a

theorem limit {c : Code X} (hc : c.ok) {f : X → ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, c.seen n f ≤ c.val f ∧ c.val f < c.seen n f + ε := by
  obtain ⟨N,h⟩ := almost_sure c he
  exact ⟨N,fun n hn => ⟨(bracket hc n hf).1,(bracket hc n hf).2.trans_lt
    (add_lt_add_right (h n hn) _)⟩⟩
end Directed.Fair.Code
