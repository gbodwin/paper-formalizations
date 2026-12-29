import Obstacle.Numbers

namespace Obstacle
open AdditiveLB AdditiveLB.Base AdditiveLB.Exact

variable {d k m : ℕ}

/-- The rows following G have type A (chain), Q (request), and optionally E (oriented edge). -/
def arcRow (a : Chains d k m × (Outer (V d k m) × Outer (V d k m))) :=
  [(chainID d k m).val a.1,(cliqueID d k m).val a.2.1,(cliqueID d k m).val a.2.2]

def edgeRow (z : Nodes d k m × Nodes d k m) :=
  [(nodeID d k m).val z.1,(nodeID d k m).val z.2]

def queryRow (q : Request (V d k m) (P d k m) k) : List ℕ :=
  [(labelID d k m).val q.label,q.disabled.toNat] ++ edgeRow q.ends ++
    q.path.map (chainID d k m).val ++ q.turns.flatMap edgeRow

def header (d k m : ℕ) :=
  [d,k,m,nCount d k m,pCount d k m ^ 2,radius k,cost k]

private theorem pairs_length (l : List (Nodes d k m × Nodes d k m)) :
    (l.flatMap edgeRow).length = l.length*2 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,List.length_append,ih,List.length_cons,
      Nat.succ_mul]; exact Nat.add_comm ..

theorem field_count (h : 0 < k) (ids : List ℕ) :
    let out := generate d k m h (byNumber d k m ids)
    (header d k m).length + (out.rows.map (fun a ↦ (arcRow a).length)).sum +
      (out.queries.map (fun q ↦ (queryRow q).length)).sum =
        7 + aCount d k m * 3 + pCount d k m ^ 2 * (4+2*k+(2*k-1)*2) := by
  obtain ⟨_,_,q,a,_⟩ := counts d k m
  simp only [generate,emit,List.map_map,Function.comp_def,arcRow,queryRow,
    List.length_append,List.length_map,pairs_length,request,route,changes,
    List.length_ofFn,edgeRow,List.length_cons,List.length_nil,List.map_const',List.sum_replicate,smul_eq_mul,q,a]
  rfl

theorem edgeRow_exact (h : 0 < k) (ids : List ℕ) (x y : Nodes d k m) :
    edgeRow (x,y) ∈ (explicit d k m h (byNumber d k m ids)).map edgeRow ↔
    (paper (Box.build d k m h) (maskSet (byNumber d k m ids))).Adj x y := by
  rw [← explicit_spec, List.mem_map]
  constructor
  · rintro ⟨⟨u,v⟩,a,e⟩
    simp only [edgeRow,List.cons.injEq] at e
    have i := (nodeID d k m).unique
    have hu : u = x := i e.1
    have hv : v = y := i e.2.1
    subst u v
    exact a
  · exact fun a ↦ ⟨_,a,rfl⟩

end Obstacle
