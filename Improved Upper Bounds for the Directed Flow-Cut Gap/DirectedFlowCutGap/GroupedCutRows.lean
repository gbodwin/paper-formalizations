import DirectedFlowCutGap.DirectDemandWire
import Mathlib.Data.List.Nodup

/-! Keep the selected arcs in row order for the binary output writer. -/
namespace DirectedFlowCutGap

structure GroupedCutRows (n : Nat) where
  arcs : List (Fin n × Fin n)
  distinct : arcs.Nodup

namespace GroupedCutRows

variable {n : Nat}

private def pairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).product (List.finRange n)

private theorem pairs_all (e : Fin n × Fin n) : e ∈ pairs n := by
  cases e
  simp [pairs]

def select (predicate : Fin n × Fin n → Bool) : GroupedCutRows n :=
  ⟨(pairs n).filter predicate, (List.nodup_finRange n).product (List.nodup_finRange n) |>.filter predicate⟩

def edges (row : GroupedCutRows n) : Finset (Fin n × Fin n) :=
  ⟨row.arcs,Multiset.coe_nodup.mpr row.distinct⟩

private theorem edges_mem (row : GroupedCutRows n) (e : Fin n × Fin n) : e ∈ row.edges ↔ e ∈ row.arcs := by
  rw [edges,Finset.mem_mk,Multiset.mem_coe]

theorem select_mem (predicate : Fin n × Fin n → Bool) (e : Fin n × Fin n) :
    e ∈ (select predicate).edges ↔ predicate e = true := by
  rw [edges_mem]
  simp [select,pairs_all e]

theorem length_le (row : GroupedCutRows n) : row.arcs.length ≤ n*n := by
  change row.edges.card ≤ _
  exact (Finset.card_le_univ row.edges).trans_eq (by simp)

theorem edges_toFinset (row : GroupedCutRows n) : row.edges = row.arcs.toFinset := by
  ext e
  rw [edges_mem,List.mem_toFinset]

def reverse (row : GroupedCutRows n) : GroupedCutRows n :=
  ⟨row.arcs.map Prod.swap,row.distinct.map (Equiv.prodComm (Fin n) (Fin n)).injective⟩

end GroupedCutRows
end DirectedFlowCutGap
