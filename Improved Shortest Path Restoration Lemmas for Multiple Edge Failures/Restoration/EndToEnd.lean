import Restoration.Meter

/-! End-to-end work of the corrected Algorithm 2 in a unit-cost register model.
A trace records executed calls, not additional invocations on replay.
The algebraic bound has only the p.16 cited matching parameters. -/
namespace Restoration.Work
open Search
noncomputable section

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E] [Fintype V]
  {G : Graph V E} {F : Finset E} {B : Matching} (C : Cited E B)
  {p : Path G} {k skip : ℕ}

def probe (C : Cited E B) (p : Path G) (F : Finset E) (z : ℕ × ℕ) :=
  reduce C G F (p.atV z.1) (p.atV z.2) (p.width z.1 z.2)

def passes (C : Cited E B) (p : Path G) (F : Finset E) (k i j : ℕ) :=
  (probe C p F (i,j)).1.card ≤ F.card/k

theorem passes_eq (p : Path G) (F : Finset E) (k : ℕ) :
    passes C p F k = Path.accepts (active C.solver) (Relax.table G F) (Relax.table G ∅)
      p (F.card/k) := by
  funext i j
  unfold passes probe Path.accepts Path.result
  rw [(reduce_spec C G F _ _ _).1]

/-- Read vertices, edges and failures, store the prefix coordinates and
compute the search depth. This reserves one scan per array, with a
bounded number of register operations per position. -/
def init (n m f : ℕ) := n + m + f + n + n + 1

def execute (C : Cited E B) (p : Path G) (F : Finset E) (k skip : ℕ) :=
  let z := traceRun (passes C p F k) p.n skip 0 (p.n+1)
  (z.1.map (fun e => (e.1,e.2,(probe C p F e).1)),
    init (Fintype.card V) (Fintype.card E) F.card +
      (z.2.map (fun e => (probe C p F e).2)).sum)

theorem trace_cost (p : Path G) (F : Finset E) (L : List (ℕ × ℕ)) :
    (L.map (fun e => (probe C p F e).2)).sum ≤
    (L.map (cost (active C.solver) (Relax.table G F) (Relax.table G ∅) p
      (price B (Fintype.card V) (Fintype.card E) F.card))).sum := by
  induction L with
  | nil => exact le_rfl
  | cons z L ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (reduce_spec C G F (p.atV z.1) (p.atV z.2) (p.width z.1 z.2)).2 ih

/-- Explicit polynomial for arbitrary finite edge lists. -/
def poly (B : Matching) (n m f : ℕ) :=
  init n m f + n * (n+1) *
    (2*f+1 + 24*(f*f)*(n + m*m + 1) + 2*(f*f) +
      (f+1)*(2*(B.coeff * (2*f+1)^B.degree) + f*(f+1)))

theorem end_to_end (v : p.Valid F 0 p.n) (simple : p.Simple)
    (hk : 0 < k) (hs : skip ≤ 1) (unit : skip = 0 → UnitWeights G) :
    let ans := execute C p F k skip
    Output p F k skip ans.1 ∧ ans.2 ≤ poly B (Fintype.card V) (Fintype.card E) F.card := by
  let s := active C.solver
  let H := Relax.table G F
  let K := Relax.table G (∅ : Finset E)
  let z := traceRun (Path.accepts s H K p (F.card/k)) p.n skip 0 (p.n+1)
  let P := price B (Fintype.card V) (Fintype.card E) F.card
  obtain ⟨eq,_,le⟩ := runtime s H K v simple hk hs unit P
  have same : ∀ e : ℕ × ℕ, (probe C p F e).1 = (Path.result s H K p e.1 e.2).1 :=
    fun e => (reduce_spec C G F (p.atV e.1) (p.atV e.2) (p.width e.1 e.2)).1
  have ok := theorem26 s H K v hk hs unit
  rw [eq] at ok
  simp only [execute,passes_eq,same]
  refine ⟨ok,Nat.add_le_add le_rfl ?_⟩
  have total := (trace_cost C p F z.2).trans le
  simpa only [P,price,envelope,distTime,Matching.budget,Nat.mul_one] using total

theorem poly_mono (B : Matching) (n f : ℕ) {m t : ℕ} (le : m ≤ t) :
    poly B n m f ≤ poly B n t f := by
  have h := Nat.mul_le_mul le le
  exact Nat.add_le_add (by unfold init; omega) (Nat.mul_le_mul_left _
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
      (Nat.mul_le_mul_left _ (by omega))) le_rfl) le_rfl))

omit [DecidableEq V] [DecidableEq E] in
theorem edges (unique : ∀ e d, Step G e (G.src d) (G.dst d) → e = d) :
    Fintype.card E ≤ Fintype.card V * Fintype.card V := by
  let key := fun e => (G.src e,G.dst e)
  have inj : Function.Injective key := by
    intro e d h
    exact unique e d (.inl ⟨(congrArg Prod.fst h).symm,(congrArg Prod.snd h).symm⟩)
  simpa only [Fintype.card_prod] using Fintype.card_le_of_injective key inj

/-- Theorems 7 and 8, including the number of vertices and faults bound
for ordinary undirected graphs. Parallel edge lists have the preceding
explicit input-size bound. No distance primitive is supplied. -/
theorem vertices_faults (v : p.Valid F 0 p.n)
    (unique : ∀ e d, Step G e (G.src d) (G.dst d) → e = d)
    (hk : 0 < k) (hs : skip ≤ 1) (unit : skip = 0 → UnitWeights G)
    (path : skip = 1 → p.Simple) :
    let n := Fintype.card V
    let ans := execute C p F k skip
    Output p F k skip ans.1 ∧ ans.2 ≤ poly B n (n*n) F.card := by
  have simple : p.Simple := by
    by_cases zero : skip = 0
    · exact Path.positive_simple v (fun e => by rw [unit zero e]; exact zero_lt_one)
    exact path (by omega)
  obtain ⟨ok,le⟩ := end_to_end C v simple hk hs unit
  exact ⟨ok,le.trans (poly_mono B _ _ (edges unique))⟩

end
end Restoration.Work

