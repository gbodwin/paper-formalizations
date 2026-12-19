import DirectedFlowCutGap.PhysicalPrefixHeap

/-! Count all reached machine states, including the initial and terminal
states. The size measure keeps binary padding, stack frames, registers
and the cursor. The external source port is outside the machine store. -/
namespace DirectedFlowCutGap.MachineSnapshots
open BinaryArithmetic (Bits)
open ImmutableReferenceSimulation ImmutableReferenceTerminal
open AddressedExecutionReadback (execute)
open PhysicalPrefixHeap (span)
variable {C : ℕ}

def registers (r : Registers Bits) :=
  r.a.length+r.b.length+r.c.length+r.d.length+4

def frame (f : Frame Bits C) := registers f.saved+C+3

def size (s : BitState C) :=
  span s.heap+(s.stack.map frame).sum+registers s.registers+s.next.length+C+4

def allowance {R : Type*} [Semiring R] (c h b : R) :=
  h*(2*b+3)+h*(4*b+4+c+3)+(4*b+4)+b+c+4

private theorem regs {r : Registers Bits} {b : ℕ} (ok : r.All (fun a => a.length ≤ b)) :
    registers r ≤ 4*b+4 := by
  unfold Registers.All at ok
  unfold registers
  omega

private theorem stack {l : List (Frame Bits C)} {b : ℕ}
    (ok : ∀ f ∈ l, f.saved.All (fun a => a.length ≤ b)) :
    (l.map frame).sum ≤ l.length*(4*b+4+C+3) := by
  induction l with
  | nil => simp
  | cons f l ih =>
    have head := regs (ok f (by simp))
    have tail := ih (fun g hg => ok g (by simp [hg]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,frame] at tail ⊢
    omega

private theorem cells {l : Heap} {b : ℕ} (ok : Heap.Bounded b l) :
    span l ≤ l.length*(2*b+3) := by
  induction l with
  | nil => simp [span]
  | cons f l ih =>
    have head := ok f (by simp)
    have tail := ih (fun g hg => ok g (by simp [hg]))
    have bound : cellSize f ≤ 2*b+3 := by
      cases f <;> simp only [Cell.Bounded,cellSize] at head ⊢ <;> omega
    simp only [span,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at tail ⊢
    omega

theorem one {s : BitState C} {h b : ℕ} (ok : s.Bounded h b) :
    size s ≤ allowance C h b := by
  obtain ⟨n,cursor,heap,reg,frames⟩ := ok
  unfold State.records at n
  have a := (cells heap).trans (Nat.mul_le_mul_right _ (show s.heap.length ≤ h by omega))
  have v := (stack frames).trans (Nat.mul_le_mul_right _ (show s.stack.length ≤ h by omega))
  have r := regs reg
  unfold size allowance
  omega

def capture (p : Program C) : ℕ → BitState C → List (BitState C)
  | 0, s => [s]
  | n+1, s => s :: match (attempt p s).result with
    | none => []
    | some r => capture p n r.state

theorem exact_last {p : Program C} {n : ℕ} {s : BitState C}
    {out : AddressedExecutionReadback.Execution C} (ok : execute p n s = some out) :
    (capture p n s).getLast? = some out.state := by
  induction n generalizing s out with
  | zero =>
    rw [execute] at ok
    split at ok
    · cases ok; rfl
    · contradiction
  | succ n ih =>
    rw [execute] at ok
    rw [capture]
    cases h : (attempt p s).result with
    | none => simp only [h,Option.some.injEq] at ok; subst out; rfl
    | some r =>
      cases e : execute p n r.state with
      | none => simp [h,e] at ok
      | some tail =>
        simp only [h,e,Option.map_some,Option.some.injEq] at ok
        subst out
        have last := ih e
        change (s :: capture p n r.state).getLast? = some tail.state
        cases g : capture p n r.state with
        | nil => simp [g] at last
        | cons a l => rw [g] at last; exact last

def budget {R : Type*} [Semiring R] (c h b n : R) :=
  (n+1)*allowance c (h+n) (b+n)

theorem all_states {p : Program C} {h b : ℕ} {s : BitState C} (n : ℕ)
    (ok : s.Bounded h b) :
    (capture p n s).length ≤ n+1 ∧
    ((capture p n s).map size).sum ≤ budget C h b n := by
  induction n generalizing s h b with
  | zero => simpa [capture,budget] using one ok
  | succ n ih =>
    have head := one (ok.mono (Nat.le_add_right h (n+1)) (Nat.le_add_right b (n+1)))
    rw [capture,attempt_result]
    cases ht : tick p s with
    | none =>
      simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,
        List.sum_nil,Nat.add_zero,budget,Nat.add_mul,Nat.one_mul]
      constructor <;> omega
    | some r =>
      obtain ⟨steps,rest⟩ := ih (tick_controlled ok ht).1
      unfold budget at rest
      rw [show h+1+n=h+(n+1) by omega,show b+1+n=b+(n+1) by omega] at rest
      simp only [List.length_cons,List.map_cons,List.sum_cons,budget,Nat.add_mul,Nat.one_mul] at *
      constructor <;> omega

end DirectedFlowCutGap.MachineSnapshots
