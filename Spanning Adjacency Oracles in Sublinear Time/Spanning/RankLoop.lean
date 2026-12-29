import Spanning.RankExchange

namespace Spanning.Shuffle
open Random Finset
variable {J X Y A : Type} [DecidableEq J] [Fintype J]

def issue (source : J → (Y → Code A) → Code A) (finish : (J → Y) → Code A) :
    List J → (J → Y) → Code A
| [],a => finish a
| j::js,a => source j (fun y => issue source finish js (Function.update a j y))

def fill (T : J → X → Y) (vs : List J) (a : J → Y) (z : J → X) :=
  fun i => if i ∈ vs then T i (z i) else a i

omit [Fintype J] in
theorem fill_exchange (T : J → X → Y) (vs : List J) (a : J → Y) (z : J → X)
    (j : J) (x : X) (no : j ∉ vs) :
    fill T vs (Function.update a j (T j x)) z =
      fill T (j::vs) a (Function.update z j x) := by
  funext i
  by_cases eq : i = j
  · subst i
    simp [fill,no]
  · simp [fill,eq]

theorem issue_law (loss : Option A → ℚ) (D : J → Finset X) (T : J → X → Y)
    (source : J → (Y → Code A) → Code A) (finish : (J → Y) → Code A)
    (live : ∀ j, (D j).Nonempty)
    (law : ∀ j f, Program.ideal loss (source j f) =
      expectation (D j) (fun x => Program.ideal loss (f (T j x))))
    (vs : List J) (nd : vs.Nodup) (a : J → Y) :
    Program.ideal loss (issue source finish vs a) =
      expectation (Fintype.piFinset D) (fun z => Program.ideal loss (finish (fill T vs a z))) := by
  induction vs generalizing a with
  | nil =>
    have e (z : J → X) : fill T [] a z = a := by funext i; simp [fill]
    simp only [issue,e,constant (Fintype.piFinset_nonempty.mpr live)]
  | cons j js ih =>
    obtain ⟨no,d⟩ := List.nodup_cons.mp nd
    rw [issue,law,← exchange D j (live j)]
    simp only [ih d,fill_exchange T js _ _ j _ no]

omit [Fintype J] in
theorem issue_bound (source : J → (Y → Code A) → Code A) (finish : (J → Y) → Code A)
    {w b s : ℕ} (step : ∀ j f u, (∀ y, Program.budget w (f y) u) →
      Program.budget w (source j f) (u+s))
    (done : ∀ a, Program.budget w (finish a) b) (vs : List J) (a : J → Y) :
    Program.budget w (issue source finish vs a) (b+vs.length*s) := by
  induction vs generalizing a with
  | nil => simpa [issue] using done a
  | cons j js ih =>
    rw [issue,List.length_cons,Nat.succ_mul,← Nat.add_assoc]
    exact step _ _ _ fun _ => ih _

end Spanning.Shuffle
