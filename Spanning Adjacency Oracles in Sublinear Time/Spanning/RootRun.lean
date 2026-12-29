import Spanning.RootSized

namespace Spanning.Price
open Regular Finset
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
  {n : ℕ} {I : Input n} {D C r : K}

noncomputable def runRoot (m : Mode) (p : Band I.graph D C) (rp : 1 ≤ r)
    (x : Seed n C r) : Memory.CPU.Task (Regular.Query n) :=
  if h : r ≤ C*D then
    let q := runReal m (applicable p rp h) x
    ⟨q.val,q.steps+1⟩
  else ⟨none,1⟩

def Meets (I : Input n) (m : Mode) (C r : K) (q : Memory.CPU.Task (Regular.Query n)) :=
  (q.steps:K) ≤ cap n C r + 1 ∧ ∃ H, Decodes m I q.val H ∧ Optimal I.graph m C r H

open Classical in
theorem root_runtime (hn : 1 < n) (p : Band I.graph D C) (rp : 1 ≤ r) (m : Mode)
    (eq : Root m r n) :
    n^21*(univ.filter fun x : Seed n C r =>
      ¬Meets I m C r (runRoot m p rp x)).card ≤ Fintype.card (Seed n C r) := by
  by_cases h : r ≤ C*D
  · refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_))
      (regular_runtime m hn (applicable p rp h))
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨a,?_⟩
    rintro ⟨t,H,d,g⟩
    apply b
    rw [runRoot,dite_eq_left h]
    refine ⟨?_,H,d,reaches (applicable p rp h) eq g⟩
    simpa using add_le_add_left t (1:K)
  · have ok (x : Seed n C r) : Meets I m C r (runRoot m p rp x) := by
      rw [runRoot,dite_eq_right h]
      refine ⟨?_,I.graph,direct m I,optimal_input p rp (lt_of_not_ge h) m⟩
      have a := cap_one n C rp
      simp only [Nat.cast_one]
      linarith
    simp [ok]

open Classical in
theorem corollary_4_2 (hn : 1 < n) (p : Band I.graph D C) (rp : 1 ≤ r) (eq : r^2 = n) :
    n^21*(univ.filter fun x : Seed n C r =>
      ¬Meets I .three C r (runRoot .three p rp x)).card ≤ Fintype.card (Seed n C r) :=
  root_runtime hn p rp .three eq

open Classical in
theorem corollary_5_4 (hn : 1 < n) (p : Band I.graph D C) (rp : 1 ≤ r) (eq : r^3 = n) :
    n^21*(univ.filter fun x : Seed n C r =>
      ¬Meets I .five C r (runRoot .five p rp x)).card ≤ Fintype.card (Seed n C r) :=
  root_runtime hn p rp .five eq

end Spanning.Price
