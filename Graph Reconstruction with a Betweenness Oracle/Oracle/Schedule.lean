import Oracle.Meter

namespace Oracle
open SimpleGraph Classical
noncomputable section
variable {V : Type} {P : SimpleGraph V → Prop} {F : ℕ → ℕ} {ε : ℚ} {j : ℕ}

def Schedule (P : SimpleGraph V → Prop) (F : ℕ → ℕ) (ε : ℚ) (j : ℕ) :=
  ∃ k, ∃ t : Program V (SimpleGraph V × ℕ) k, t.Meter Prod.snd 0 ∧
    ∀ G, P G → t.E G (fun a => bit (a.1 ≠ G)) ≤ 0 ∧
      ∀ i, j ≤ i → Bound G (2^i) →
        t.E G (fun a => bit (4*F i < a.2 + 2*F j)) ≤ ε

/-- Run one verified guess and continue only after rejection. Reserve
twice this stage's unit cost in the tail inequality for earlier guesses. -/
theorem schedule_step (a : Attempt P (2^j) (2*F j) ε) (next : Schedule P F ε (j+1))
    (double : ∀ i, 2*F i ≤ F (i+1)) (pos : 0 ≤ ε) :
    Schedule P F ε j := by
  obtain ⟨t,h⟩ := a
  obtain ⟨k,u,meter,ok⟩ := next
  let f (x : SimpleGraph V × ℕ) := (x.1,x.2+2*F j)
  let v : Option (SimpleGraph V) → Program V (SimpleGraph V × ℕ) (0+k) :=
    fun x => match x with
    | none => u.bind (fun y => .ret (k := 0) (f y))
    | some H => .ret (H,2*F j)
  refine ⟨_,t.bind v,?_,fun G p => ⟨?_,?_⟩⟩
  · apply Program.meter_bind
    intro x
    cases x with
    | none =>
      rw [Nat.zero_add]
      simpa only [Nat.zero_add] using u.meter_map _ meter f Prod.snd (2*F j) (fun _ => rfl)
    | some H => exact Nat.le_of_eq (Nat.zero_add _)
  · rw [Program.E_bind]
    apply le_trans _ (h G p).1
    apply Program.mono
    intro x
    cases x with
    | none =>
      simp only [v,Program.E_bind,Program.E,f]
      simpa [bit] using (ok G p).1
    | some H => by_cases e : H = G <;> simp [v,Program.E,bit,e]
  · intro i ji bd
    rw [Program.E_bind]
    rcases ji.eq_or_lt with rfl|lt
    · apply le_trans _ ((h G p).2 bd)
      apply Program.mono
      intro x
      cases x with
      | none =>
        apply le_trans _ (le_trans (Program.const (v none) (G := G) (1:ℚ)).le (by simp [bit]))
        exact Program.mono _ (fun _ => bit₁ _)
      | some H => simp [v,Program.E,bit,show ¬4*F j < 2*F j + 2*F j by omega]
    · have mono : Monotone F := monotone_nat_of_le_succ (fun x => by have := double x; omega)
      have prev := mono lt.le
      apply le_trans _ (Program.const t (G := G) ε).le
      apply Program.mono
      intro x
      cases x with
      | none =>
        simp only [v,Program.E_bind,Program.E,f]
        apply le_trans _ ((ok G p).2 i lt bd)
        apply Program.mono
        intro y
        have := double j
        unfold bit
        split <;> split <;> first | omega | norm_num
      | some H =>
        simpa [v,Program.E,bit,show ¬4*F i < 2*F j + 2*F j by omega] using pos

theorem schedule [Fintype V] (attempt : ∀ i, 2^i < Fintype.card V →
    Attempt P (2^i) (2*F i) ε) (double : ∀ i, 2*F i ≤ F (i+1))
    (big : ∀ i, Fintype.card V ≤ 2^i → 4*(Fintype.card V)^2 ≤ 2*F i)
    (pos : 0 ≤ ε) (m : ℕ) (stop : Fintype.card V ≤ 2^(j+m)) :
    Schedule P F ε j := by
  have last (b : ℕ) (e : Fintype.card V ≤ 2^b) : Schedule P F ε b := by
    obtain ⟨t,ht⟩ := (theorem9 V).weaken (big b e)
    refine ⟨_,t.prog.bind (fun G => .ret (k := 0) (G,2*F b)),?_,fun G _ => ⟨?_,?_⟩⟩
    · apply Program.meter_bind
      intro G
      exact Nat.le_of_eq (Nat.zero_add _)
    · rw [Program.E_bind,Tree.exactE,ht G trivial]
      simp [Program.E,bit]
    · intro i ji _
      have mono : Monotone F := monotone_nat_of_le_succ (fun x => by have := double x; omega)
      have := mono ji
      rw [Program.E_bind,Tree.exactE]
      simpa [Program.E,bit,show ¬4*F i < 2*F b + 2*F b by omega] using pos
  induction m generalizing j with
  | zero => exact last j stop
  | succ r ih =>
    by_cases e : Fintype.card V ≤ 2^j
    · exact last j e
    · apply schedule_step (attempt j (by omega)) _ double pos
      exact ih (j := j+1) (by rw [show j+1+r = j+(r+1) by omega]; exact stop)
end
end Oracle
