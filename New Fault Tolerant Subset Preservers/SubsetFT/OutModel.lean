import SubsetFT.PrintedBands
namespace SubsetFT.Outgoing
open Rect Unlabelled Directed
variable {n d m : Nat} {G H : Rel n} {u v r s x t : Fin n} {R S U : Hit.V n}

/-- Allow all possible last arcs of shortest paths from the specified roots,
including ties, rather than just a single outgoing shortest tree per root. -/
def allOut (G : Rel n) (U : Hit.V n) : Rel n :=
  fun u v => G u v ∧ ∃ r, r ∈ U ∧ ∃ a, Walk G (unit n) r u a ∧ Best G (unit n) r v (a+1)

theorem treeEdge {p : Fin n → Fin n} (ord : Forward G)
    (out : Out G (tree G p) (unit n) r) (mem : r ∈ U)
    (e : tree G p u v) (reachable : Reach G r u) : allOut G U u v := by
  obtain ⟨a,q⟩ := reachable
  obtain ⟨b,h⟩ := shortest (positive G) (Walk.step q e.1)
  have ne : r.val < v.val := Nat.lt_of_le_of_lt (increasing ord q) (ord e.1)
  have recov := out.2 h
  cases recov with
  | nil => exact False.elim (Nat.lt_irrefl _ ne)
  | @step j _ k pre f =>
    obtain rfl := f.2.symm.trans e.2
    exact ⟨e.1,r,mem,k,pre.mono out.1,h⟩

/-- For every ordered pair within the cutoff, allow an arbitrary list
of one extra arc per intact path vertex, even for endpoints and self pairs. -/
def Legal (G : Rel n) (L : Nat) (i : Fin n × Fin n) (D : Edges n) :=
  D = [] ∨ ∃ a, Best G (unit n) i.1 i.2 a ∧ a ≤ L ∧ D.length ≤ a+1

def Output (G : Rel n) (S R : Hit.V n) (H : Rel n) :=
  let U := S ++ R
  ∃ (L : Nat) (B : Fin n × Fin n → Edges n), (∀ i, i ∈ cross U U → Legal G L i (B i)) ∧
    ∀ u v, H u v → allOut G U u v ∨ (u,v) ∈ (cross U U).flatMap B

def Works (G : Rel n) (S R : Hit.V n) :=
  ∃ H, Output G S R H ∧ Preserves G H (unit n) (productPairs S S) (single true true)

theorem budget (out : Output G S R H)
    (small : ∀ u, u ∈ S ++ R → ∀ v a, Best G (unit n) u v a → a ≤ 2) :
    ∃ D : Edges n, D.length ≤ (S.length + R.length)^2*3 ∧
      ∀ u v, H u v → allOut G (S ++ R) u v ∨ (u,v) ∈ D := by
  obtain ⟨L,B,g,k⟩ := out
  refine ⟨_,?_,k⟩
  rw [List.length_flatMap,Nat.pow_two,← List.length_append,← cross_len]
  apply sumBound
  intro i hi
  rcases g i hi with e|⟨a,h,_,l⟩
  · simp [e]
  have := small i.1 (cross_mem.mp hi).1 i.2 a h
  omega
end SubsetFT.Outgoing
