import WriteRequestArc
import GreedyShortcuts.ChainCoverSolverResources

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordCodec PriceInput
open Vertex

private def splitBounded {n : ℕ} (k : ℕ) (row : Vertex (Fin n) × Vertex (Fin n)) : BoundedArc (4*n+2) :=
  let a := toArc k row
  ⟨⟨compactIndex n a.tail,compactIndex n a.head,a.price⟩,a.limit⟩

def splitDirectRow (n k : ℕ) : BoundedArc (4*n+2) := splitBounded k (.source,.sink)

def splitLocalRows {n : ℕ} (k : ℕ) (v : Fin n) : List (BoundedArc (4*n+2)) :=
  [(Vertex.source,entry v),(entry v,bypass v),(bypass v,exit v),
    (entry v,mark v),(mark v,exit v),(exit v,Vertex.sink)].map (splitBounded k)

def splitBetweenRow {n : ℕ} (k : ℕ) (row : Fin n × Fin n) : BoundedArc (4*n+2) :=
  splitBounded k (exit row.1,entry row.2)

/-- These are the initial direct row, six rows for every compact
vertex, and the original edge rows in input order. -/
theorem preparedSplitRequest_rows (p : Prepared) (ell : ℕ) :
    (preparedSplitRequest p ell).arcs =
      let n := p.labels.size
      let k := min ell n
      splitDirectRow n k :: ((List.finRange n).flatMap (splitLocalRows k)++p.edges.map (splitBetweenRow k)) := by
  simp only [preparedSplitRequest,arcs,edgePairs,List.map_map,List.map_cons,List.map_append,List.map_flatMap]
  rfl

/-- Five wire words before integer encoding, plus the sign of the cost. -/
def splitArcWords {n : ℕ} (a : BoundedArc n) : List ℕ :=
  [a.arc.tail.val,a.arc.head.val,a.limit,a.arc.cost.natAbs,if a.arc.cost < 0 then 1 else 0]

theorem splitLocalRows_values {n : ℕ} (k : ℕ) (v : Fin n) :
    (splitLocalRows k v).map splitArcWords =
      let b := 1+4*v.val
      [[0,b,k,0,0],[b,b+1,k,0,0],[b+1,b+3,k,0,0],
       [b,b+2,1,1,1],[b+2,b+3,1,0,0],[b+3,4*n+1,k,0,0]] := by
  let G : Fin n → Fin n → Prop := fun _ _ => False
  have words {x y : Vertex (Fin n)} (h : edge G x y) : splitArcWords (splitBounded k (x,y)) =
      [(compactIndex n x).val,(compactIndex n y).val,capacity G k x y,
        (cost x y).natAbs, if cost x y < 0 then 1 else 0] := by
    have hArc := arc_spec G k h
    change [(compactIndex n x).val,(compactIndex n y).val,(toArc k (x,y)).limit,
      (toArc k (x,y)).price.natAbs,if (toArc k (x,y)).price < 0 then 1 else 0] = _
    rw [hArc.1,hArc.2]
  have a : edge G .source (entry v) := edge_source_entry G v
  have b : edge G (entry v) (bypass v) := rfl
  have c : edge G (bypass v) (exit v) := rfl
  have d : edge G (entry v) (mark v) := rfl
  have e : edge G (mark v) (exit v) := rfl
  have f : edge G (exit v) .sink := edge_exit_sink G v
  have hs : (compactIndex n .source).val = 0 := rfl
  have ht : (compactIndex n .sink).val = 4*n+1 := rfl
  have hentry : (compactIndex n (entry v)).val = 1+4*v.val := rfl
  have hbypass : (compactIndex n (bypass v)).val = 1+4*v.val+1 := rfl
  have hmark : (compactIndex n (mark v)).val = 1+4*v.val+2 := rfl
  have hexit : (compactIndex n (exit v)).val = 1+4*v.val+3 := rfl
  simp only [splitLocalRows,List.map_cons,List.map_nil,words a,words b,words c,words d,words e,words f,
    hs,ht,hentry,hbypass,hmark,hexit,capacity_into_mark,capacity_out_of_mark]
  simp [capacity,cost,markInput,markOutput,edge,entry,bypass,mark,exit]

theorem splitDirectRow_words (n k : ℕ) :
    splitArcWords (splitDirectRow n k) = [0,4*n+1,k,0,0] := rfl

theorem splitBetweenRow_words {n : ℕ} (k : ℕ) (u v : Fin n) :
    splitArcWords (splitBetweenRow k (u,v)) = [1+4*u.val+3,1+4*v.val,k,0,0] := rfl

/-- Source emits k flow units and the final split vertex receives k. -/
theorem splitRequest_supplyValues (p : Prepared) (ell : ℕ) :
    (preparedSplitRequest p ell).externalInstance.demand =
      let n := p.labels.size
      let k := min ell n
      (k : ℤ)::(List.replicate (4*n) 0++[-(k : ℤ)]) := by
  let n := p.labels.size
  let k := min ell n
  change (Vector.ofFn (fun i : Fin (4*n+2) =>
    if i = compactIndex n .source then (k : ℤ) else if i = compactIndex n .sink then -(k : ℤ) else 0)).toList =
      (k : ℤ)::(List.replicate (4*n) 0++[-(k : ℤ)])
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [Vector.getElem_toList,Vector.getElem_ofFn]
    by_cases hZero : i=0
    · subst i
      simp [compactIndex]
    · let j := i-1
      have hI : i = j+1 := by dsimp only [j]; omega
      have hS : i < 4*n+2 := by simpa using h₁
      change (if (⟨i,hS⟩ : Fin (4*n+2)) = compactIndex n .source then (k : ℤ)
        else if (⟨i,hS⟩ : Fin (4*n+2)) = compactIndex n .sink then -(k : ℤ) else 0) = _
      have hFirst : (⟨i,hS⟩ : Fin (4*n+2)) ≠ compactIndex n .source :=
        fun h => hZero (congrArg Fin.val h)
      have hLast : (⟨i,hS⟩ : Fin (4*n+2)) = compactIndex n .sink ↔ i = 4*n+1 := Fin.ext_iff
      simp only [hFirst,ite_false,hLast]
      change _ = ((k : ℤ)::(List.replicate (4*n) 0++[-(k : ℤ)]))[i]
      simp only [hI,List.getElem_cons_succ]
      by_cases h : j < 4*n
      · rw [List.getElem_append_left (by simpa using h),List.getElem_replicate]
        rw [ite_eq_right (show j+1 ≠ 4*n+1 by omega)]
      · have hj : j=4*n := by omega
        rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt h)]
        simp [hj]

end GreedyShortcuts.ChainCoverFlow.SparseInput
