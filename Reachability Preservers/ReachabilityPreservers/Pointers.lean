import ReachabilityPreservers.Accounting
namespace ReachabilityPreservers.Jump
open Finset
variable {α : Type*} [DecidableEq α] {p : α → List α} {x y : List α}

/-- Pointer table indexed by the jump level and the head label. Nil is
the distinguished root. The recurrence uses two reads at the prior level. -/
def table (p : α → List α) : ℕ → Option α → Option α
  | 0, none => none
  | 0, some a => (p a).head?
  | j+1, a => table p j (table p j a)

omit [DecidableEq α] in
theorem table_eq (h : Valid p x) (j : ℕ) :
    table p j x.head? = (x.drop (2^j)).head? := by
  induction j generalizing x with
  | zero =>
    cases x with
    | nil => rfl
    | cons a xs => simp [table,← h [] a xs rfl]
  | succ j ih =>
    rw [table,ih h,ih (h.drop _),List.drop_drop,pow_succ,Nat.mul_two]

/-- Each level charges one branch and at most one pointer read. -/
def climb (p : α → List α) : ℕ → ℕ → Option α → Option α × ℕ
  | 0, _, a => (a,0)
  | b+1, i, a =>
    if 2^b ≤ i then
      let r := climb p b (i-2^b) (table p b a)
      (r.1,2+r.2)
    else
      let r := climb p b i a
      (r.1,1+r.2)

omit [DecidableEq α] in
theorem climb_spec (h : Valid p x) (b i : ℕ) :
    (climb p b i x.head?).1 = (liftBy b i x).head? ∧
    (climb p b i x.head?).2 ≤ 2*b := by
  induction b generalizing x i with
  | zero => exact ⟨rfl,le_rfl⟩
  | succ b ih =>
    rw [climb,liftBy]
    split
    · rw [table_eq h]
      obtain ⟨u,v⟩ := ih (h.drop (2^b)) (i-2^b)
      exact ⟨u,by simp only; omega⟩
    obtain ⟨u,v⟩ := ih h i
    exact ⟨u,by simp only; omega⟩

def joinAt (p : α → List α) : ℕ → Option α → Option α → Option α × ℕ
  | 0, a, _ => (table p 0 a,1)
  | b+1, a, c =>
    let v := table p b a
    let w := table p b c
    let r := if v = w then joinAt p b a c else joinAt p b v w
    (r.1,3+r.2)

theorem join_spec (h : Valid p x) (t : Valid p y) (b : ℕ) :
    (joinAt p b x.head? y.head?).1 = (converge b x y).head? ∧
    (joinAt p b x.head? y.head?).2 = 3*b+1 := by
  induction b generalizing x y with
  | zero => exact ⟨table_eq h 0,rfl⟩
  | succ b ih =>
    rw [joinAt,converge,table_eq h,table_eq t]
    simp only
    split
    · obtain ⟨u,v⟩ := ih h t
      exact ⟨u,by omega⟩
    obtain ⟨u,v⟩ := ih (h.drop _) (t.drop _)
    exact ⟨u,by omega⟩

def combine (p : α → List α) (b i j : ℕ) (a c : Option α) : Option α × ℕ :=
  let v := climb p b (i-j) a
  let w := climb p b (j-i) c
  let r := if v.1 = w.1 then (v.1,0) else joinAt p b v.1 w.1
  (r.1, v.2+w.2+5+r.2)

theorem combine_spec (h : Valid p x) (t : Valid p y) (b : ℕ)
    (hx : x.length < 2^b) (hy : y.length < 2^b) :
    let z := combine p b x.length y.length x.head? y.head?
    z.1 = (meet b x y).head? ∧ z.2 + 3*b + 6 ≤ Uniform.arcSlots b := by
  obtain ⟨u,v⟩ := climb_spec h b (x.length-y.length)
  obtain ⟨w,c⟩ := climb_spec t b (y.length-x.length)
  simp only [combine,meet,u,w,Uniform.arcSlots,liftBy_eq _ _ x (by omega : x.length-y.length < 2^b),
    liftBy_eq _ _ y (by omega : y.length-x.length < 2^b)]
  split
  · exact ⟨rfl,by omega⟩
  obtain ⟨a,d⟩ := join_spec (h.drop (x.length-y.length)) (t.drop (y.length-x.length)) b
  exact ⟨a,by omega⟩

end ReachabilityPreservers.Jump
