import Directed.LiftContract
namespace Directed.Potential
open Height Poly
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (U : Finset V) (a b : V) (B : ℚ)

abbrev Plan (V : Type) := (Col V → ℚ) × (Row V → ℚ)
abbrev Raw (V : Type) [Fintype V] := Fin (jointCols (Fintype.card V)) → ℚ

def query : Instance (jointRows (Fintype.card V)) (jointCols (Fintype.card V)) :=
  present (indexJR (Emit.index V)) (indexJC (Emit.index V))
    (joint (matrix G U b) (rhs G a B) cost) (bounds (rhs G a B) cost)

def unroll (t : Raw V) : Plan V :=
  let f := t ∘ indexJC (Emit.index V)
  (fst f,snd f)

def roll (z : Plan V) : Raw V := (Sum.elim z.1 z.2) ∘ (indexJC (Emit.index V)).symm

theorem unroll_roll (z : Plan V) : unroll (roll z) = z := by
  apply Prod.ext
  · funext j; simp [unroll,roll,fst]
  funext i; simp [unroll,roll,snd]

def Valid (p : Plan V) := Exact (matrix G U b) (rhs G a B) cost p.1 p.2
def check (p : Plan V) := decide (Exact (matrix G U b) (rhs G a B) cost p.1 p.2)

theorem query_iff (t : Raw V) : (query G U a b B).Fits t ↔ Valid G U a b B (unroll t) :=
  (present_iff ..).trans (joint_iff _)

theorem check_iff (p : Plan V) : check G U a b B p = true ↔ (query G U a b B).Fits (roll p) := by
  rw [query_iff,unroll_roll,check,decide_eq_true_eq]
  rfl

theorem zero_dual : LP.Dual (matrix G U b) cost (fun _ => (0:ℚ)) := by
  refine ⟨fun _ => le_rfl,?_⟩
  rintro (i|i) <;> simp [cost]

theorem solvable :
    (∃ t, (query G U a b B).Fits t) ↔ ∃ x, Paths G U a b B x := by
  constructor
  · rintro ⟨t,p⟩
    have q := (query_iff ..).mp p
    exact ⟨_,(exact_projection ..).mpr ⟨_,q.1,rfl⟩⟩
  rintro ⟨x,h⟩
  obtain ⟨z,p,_⟩ := (exact_projection ..).mp h
  obtain ⟨f,y,m,n,e⟩ := LP.strong p (zero_dual G U b)
  refine ⟨roll (f,y),?_⟩
  rw [query_iff,unroll_roll]
  exact ⟨m,n,e⟩

theorem short {k : ℕ} (h : Small k (4*B)) : (query G U a b B).Short k :=
  present_short _ _ (joint_bound (data_bound G U a b h))

def request (S : Solver) : Option (Plan V) := (S (query G U a b B)).map unroll

def Solved (q : Option (Plan V)) : Prop :=
  match q with
  | some p => Valid G U a b B p
  | none => ¬ ∃ x, Paths G U a b B x

theorem result {S : Solver} (h : Reliable S) : Solved G U a b B (request G U a b B S) := by
  have e : (query G U a b B).Correct (S (query G U a b B)) := h _
  change Solved G U a b B ((S (query G U a b B)).map unroll)
  cases t : S (query G U a b B) with
  | none =>
    rw [t] at e
    exact fun f => e ((solvable ..).mpr f)
  | some x =>
    rw [t] at e
    exact (query_iff ..).mp e

theorem reduction {S : Solver} {w : Work} {c d k : ℕ} (h : Polynomial S w c d)
    (m : Small k (4*B)) :
    let n := Fintype.card V
    Solved G U a b B (request G U a b B S) ∧
    w (query G U a b B) ≤ c * (capacity (jointRows n) (jointCols n) k + 1)^d :=
  ⟨result G U a b B h.correct,(h.call (short G U a b B m)).2⟩
end Directed.Potential
