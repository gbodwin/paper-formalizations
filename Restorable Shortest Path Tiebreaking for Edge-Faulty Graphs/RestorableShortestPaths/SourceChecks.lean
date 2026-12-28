import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

/-! Small source checks. These declarations record obstructions to statements and
proof estimates. They are not substitutes for the positive paper theorems. -/
namespace RestorableShortestPaths.SourceChecks
open SimpleGraph

/-- In K₂ the only edge may fail. The zero-step walk from a vertex to itself
survives, while *any* walk containing a middle edge traverses the failure. -/
theorem weighted_diagonal_obstruction :
    let G : SimpleGraph Bool := ⊤
    let e : Sym2 Bool := s(false,true)
    (∃ p : G.Walk false false, e ∉ p.edges) ∧
    ∀ (a b : Bool) (h : G.Adj a b) (l : G.Walk false a) (r : G.Walk b false),
      e ∈ (l.append (.cons h r)).edges := by
  refine ⟨⟨.nil, by simp⟩, ?_⟩
  intro a b h l r
  have hab : a ≠ b := h.ne
  have he : s(false,true) = s(a,b) := by
    cases a <;> cases b <;> first | rfl | exact Sym2.eq_swap | contradiction
  simp [Walk.edges_append, he]

/-- The two spine vertices, the two leaves, and the one interior vertex on the
length-two branch are the entire vertex set in Appendix B for f=1, d=2. -/
inductive BaseVertex | spine₁ | spine₂ | leaf₁ | leaf₂ | interior deriving DecidableEq

instance : Fintype BaseVertex where
  elems := {.spine₁,.spine₂,.leaf₁,.leaf₂,.interior}
  complete v := by cases v <;> decide

def baseAdj : BaseVertex → BaseVertex → Bool
  | .spine₁, .spine₂ | .spine₂, .spine₁
  | .spine₁, .interior | .interior, .spine₁
  | .interior, .leaf₁ | .leaf₁, .interior
  | .spine₂, .leaf₂ | .leaf₂, .spine₂ => true
  | _, _ => false

def baseGraph : SimpleGraph BaseVertex where
  Adj u v := baseAdj u v = true
  symm := ⟨by intro a b; cases a <;> cases b <;> decide⟩
  loopless := ⟨by decide⟩

theorem observation1c_base :
    Fintype.card BaseVertex = 5 ∧ Fintype.card BaseVertex ≠ 2 * 1 * 2^2 := by decide

/-- K₄ with f=1 has six choices of a singleton fault, plus the empty set.
Even restricting to distinct ordered endpoints gives 84 trials, above 4³. -/
theorem cor22_trial_count :
    (4 * 3) * (1 + Nat.choose 4 2) = 84 ∧ (4 * 3) * (1 + Nat.choose 4 2) > 4^(1+2) := by decide

/-- A fragment of the two printed clauses of Lemma 38 is inconsistent.
At f=2,d=9 the first copy contains at least two leaves. We index its first
two leaves by 0 and 1 here. Part (2)'s second union includes labels of *all*
leaves in the same copy. Part (3) requires the earlier leaf's label to cut
the later leaf's path. The contradiction is independent of any construction. -/
theorem lemma38_same_copy_obstruction {E : Type*}
    (path label : Fin 2 → Set E)
    (survival : ∀ i j, Disjoint (path i) (label j))
    (cut : ∀ i j, j < i → ¬Disjoint (path i) (label j)) : False :=
  cut 1 0 (by decide) (survival 1 0)

end RestorableShortestPaths.SourceChecks
