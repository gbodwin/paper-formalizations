import GreedyShortcuts.ComputedPathFour

/-! An append-free output program for the path-shortcut construction.
The work model charges one dispatch for each command, including an output
write, and the stated local word-operation charge at a `localWork` command.
The interpreter pushes directly onto an accumulator. Its composition
command does not traverse or copy either argument's output list. -/
namespace GreedyShortcuts.PathOutput

inductive Program where
  | done
  | emit (edge : ℕ × ℕ)
  | seq (left right : Program)
  | localWork (operations : ℕ) (rest : Program)

def Program.write : Program → List (ℕ × ℕ) → List (ℕ × ℕ)
  | .done, tail => tail
  | .emit edge, tail => edge :: tail
  | .seq left right, tail => left.write (right.write tail)
  | .localWork _ rest, tail => rest.write tail

def Program.output (p : Program) : List (ℕ × ℕ) := p.write []

def Program.work : Program → ℕ
  | .done => 1
  | .emit _ => 1
  | .seq left right => left.work + right.work + 1
  | .localWork operations rest => operations + rest.work + 1

theorem Program.write_eq (p : Program) (tail : List (ℕ × ℕ)) :
    p.write tail = p.output ++ tail := by
  induction p generalizing tail with
  | done => rfl
  | emit => rfl
  | seq left right ihLeft ihRight =>
    change left.write (right.write tail) = left.write (right.write []) ++ tail
    rw [ihLeft (right.write tail), ihLeft (right.write []), ihRight tail]
    exact (List.append_assoc _ _ _).symm
  | localWork _ rest ih => exact ih tail

@[simp] theorem Program.output_done : Program.done.output = [] := rfl
@[simp] theorem Program.output_emit (e : ℕ × ℕ) : (Program.emit e).output = [e] := rfl

@[simp] theorem Program.output_seq (p q : Program) :
    (Program.seq p q).output = p.output ++ q.output :=
  p.write_eq q.output

@[simp] theorem Program.output_localWork (n : ℕ) (p : Program) :
    (Program.localWork n p).output = p.output := rfl

theorem Program.length_output_le_work (p : Program) : p.output.length ≤ p.work := by
  induction p with
  | done => simp [work]
  | emit => simp [work]
  | seq p q hp hq => simp only [output_seq,List.length_append,work]; omega
  | localWork n p hp => simp only [output_localWork,work]; omega

/-- Compose the commands for indices `0,…,n-1`. The eight local units
per iteration cover the loop test, index update, and control operations. -/
def loop : ℕ → (ℕ → Program) → Program
  | 0,_ => .done
  | n+1,f => .localWork 8 (.seq (loop n f) (f n))

@[simp] theorem mem_loop {x : ℕ × ℕ} (n : ℕ) (f : ℕ → Program) :
    x ∈ (loop n f).output ↔ ∃ i < n, x ∈ (f i).output := by
  induction n with
  | zero => simp [loop]
  | succ n ih =>
    simp only [loop,Program.output_localWork,Program.output_seq,List.mem_append,ih]
    constructor
    · rintro (⟨i,hi,h⟩ | h)
      · exact ⟨i,by omega,h⟩
      · exact ⟨n,by omega,h⟩
    · rintro ⟨i,hi,h⟩
      by_cases hlt : i < n
      · exact Or.inl ⟨i,hlt,h⟩
      · have : i = n := by omega
        subst i
        exact Or.inr h

theorem loop_work (n : ℕ) (f : ℕ → Program) :
    (loop n f).work = 1 + ∑ i ∈ Finset.range n, (f i).work + 10*n := by
  induction n with
  | zero => simp [loop,Program.work]
  | succ n ih =>
    simp only [loop,Program.work,Finset.sum_range_succ,ih]
    omega

theorem loop_work_le (n C : ℕ) (f : ℕ → Program) (h : ∀ i < n,(f i).work ≤ C) :
    (loop n f).work ≤ 1 + (C+10)*n := by
  have hsum : ∑ i ∈ Finset.range n, (f i).work ≤ C*n := by
    apply (Finset.sum_le_sum (fun i hi => h i (Finset.mem_range.mp hi))).trans_eq
    simp [Nat.mul_comm]
  rw [loop_work,Nat.add_mul]
  omega

/-- Emit a strictly forward pair of already computed word indices. -/
def forward (i j : ℕ) : Program := .localWork 12 (if i < j then .emit (i,j) else .done)

@[simp] theorem mem_forward (e : ℕ × ℕ) (i j : ℕ) :
    e ∈ (forward i j).output ↔ i < j ∧ e = (i,j) := by
  unfold forward
  by_cases h : i < j <;> simp [h]

theorem forward_work (i j : ℕ) : (forward i j).work = 14 := by
  unfold forward
  split <;> rfl

/-- Ceiling logarithm, with the cost accumulated by the same halving
routine. A successful branch uses additions, division by two, and a
recursive call. Eight word operations cover either branch. -/
def logarithm (m : ℕ) : ℕ × ℕ :=
  if m ≤ 1 then (0,8) else
    let next := logarithm ((m+1)/2)
    (next.1+1,next.2+8)
termination_by m
decreasing_by omega

theorem logarithm_spec (m : ℕ) :
    logarithm m = (Nat.clog 2 m,8*(Nat.clog 2 m+1)) := by
  rw [logarithm]
  split_ifs with hm
  · rw [Nat.clog_of_right_le_one hm]
  · rw [logarithm_spec ((m+1)/2)]
    have hlog := Nat.clog_of_one_lt (show 1 < (2:ℕ) by decide) (show 1 < m by omega)
    rw [show m+2-1 = m+1 by omega] at hlog
    rw [hlog]
    apply Prod.ext
    · rfl
    · change 8*(Nat.clog 2 ((m+1)/2)+1)+8 = 8*(Nat.clog 2 ((m+1)/2)+1+1)
      omega
termination_by m
decreasing_by omega

end GreedyShortcuts.PathOutput
