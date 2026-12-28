import RestorableShortestPaths.Precision

/-! A synchronous finite-message cut, with arbitrary local state and
unbounded local computation. One natural code represents the tuple of
all (possibly silent) packets on the cut in one direction in one round.
Both sends depend only on the state before that round. -/
namespace RestorableShortestPaths.Precision

structure CutMachine (L R : Type*) where
  sendL : L → ℕ
  sendR : R → ℕ
  recvL : L → ℕ → L
  recvR : R → ℕ → R
  output : R → Bool

variable {L R : Type*}

def CutMachine.run (m : CutMachine L R) : ℕ → L → R → Bool
  | 0,_,r => m.output r
  | k+1,l,r => m.run k (m.recvL l (m.sendR r)) (m.recvR r (m.sendL l))

def selectL (code : ℕ → ℕ) (k : ℕ → Protocol) : ℕ → Protocol
  | 0 => k 0
  | b+1 => .left (fun x => decide (code x=b+1)) (selectL code k b) (k (b+1))

def selectR (code : ℕ → ℕ) (k : ℕ → Protocol) : ℕ → Protocol
  | 0 => k 0
  | b+1 => .right (fun y => decide (code y=b+1)) (selectR code k b) (k (b+1))

theorem selectL_run (code : ℕ → ℕ) (k : ℕ → Protocol) (x y b : ℕ) (h : code x ≤ b) :
    (selectL code k b).run x y=(k (code x)).run x y := by
  induction b with
  | zero => simp [selectL,show code x=0 by omega]
  | succ b ih =>
    by_cases eq : code x=b+1
    · simp [selectL,Protocol.run,eq]
    · simp [selectL,Protocol.run,eq,ih (by omega)]

theorem selectR_run (code : ℕ → ℕ) (k : ℕ → Protocol) (x y b : ℕ) (h : code y ≤ b) :
    (selectR code k b).run x y=(k (code y)).run x y := by
  induction b with
  | zero => simp [selectR,show code y=0 by omega]
  | succ b ih =>
    by_cases eq : code y=b+1
    · simp [selectR,Protocol.run,eq]
    · simp [selectR,Protocol.run,eq,ih (by omega)]

/-- Simulate an arbitrary synchronous local-state algorithm by a finite
binary communication tree. The loop index may be part of the local state.
Only the number of rounds and packet alphabet are bounded. -/
def CutMachine.compile (m : CutMachine L R) (A B : ℕ) :
    ℕ → (ℕ → L) → (ℕ → R) → Protocol
  | 0,_,r => .answer (fun y => m.output (r y))
  | k+1,l,r =>
    selectL (fun x => m.sendL (l x)) (fun a =>
      selectR (fun y => m.sendR (r y)) (fun b =>
        m.compile A B k (fun x => m.recvL (l x) b) (fun y => m.recvR (r y) a)) B) A

theorem CutMachine.compile_correct (m : CutMachine L R) (A B rounds : ℕ)
    (ha : ∀ l, m.sendL l ≤ A) (hb : ∀ r, m.sendR r ≤ B) (l : ℕ → L) (r : ℕ → R) (x y : ℕ) :
    (m.compile A B rounds l r).run x y=m.run rounds (l x) (r y) := by
  induction rounds generalizing l r with
  | zero => rfl
  | succ k ih =>
    rw [CutMachine.compile,selectL_run _ _ _ _ _ (ha _),selectR_run _ _ _ _ _ (hb _)]
    exact ih _ _

theorem no_bounded_round_comparison (m : CutMachine L R) (A B rounds : ℕ)
    (ha : ∀ l, m.sendL l ≤ A) (hb : ∀ r, m.sendR r ≤ B) (l : ℕ → L) (r : ℕ → R) :
    ¬∀ x y, x≠y → m.run rounds (l x) (r y)=decide (x<y) := by
  intro h
  apply no_finite_exact_comparison (m.compile A B rounds l r)
  intro x y hn
  exact (m.compile_correct A B rounds ha hb l r x y).trans (h x y hn)

end RestorableShortestPaths.Precision
