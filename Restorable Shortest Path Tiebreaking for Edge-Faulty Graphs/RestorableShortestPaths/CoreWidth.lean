import RestorableShortestPaths.CoreTrees

/-!
# Arithmetic model for the deterministic replacement algorithms

The exact-arithmetic RAM stores a long integer in one register. A multiply
by three for each input edge and two signed additions per edge construct
the adjacency weights. Each scanned directed record contributes one long
addition, and its relaxation at most one long comparison. These operations
and copies of registers are unit cost in this model. Theorems below bound
the necessary magnitudes, including offers that lose a relaxation.

All other operations use standard RAM cells for vertex addresses, bounded
indices, hop distances and pointers to linked records. Array functions
are extensional descriptions of indexed loads and stores. Powers of two
used by the interval tree can be shared in an index table. The work counts
measure visits, each involving a bounded number of RAM operations. They
exclude bookkeeping that computes the work certificates themselves.
In particular the exact-arithmetic bound is not a bit-complexity bound
for the ternary construction or an execution-time claim for Lean lists.
-/

namespace RestorableShortestPaths.BFS

universe u

def width (n m : Nat) := n.log2 + 1 + (1 + 2*m)

theorem radix_bound (m : Nat) : 2 * 3^m ≤ 2 ^ (1 + 2*m) := by
  rw [Nat.pow_add,Nat.pow_mul]
  exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (show 3 ≤ (2:Nat)^2 by decide) _)

theorem long_bound (n m : Nat) :
    n * (2 * 3^m) < 2 ^ width n m := by
  rw [width,Nat.pow_add]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left n (radix_bound m))
    (Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.pow_pos (by decide)))

variable {V : Type u} [DecidableEq V] {G : Graph V} {E p : Route V} {s x : V}
    {k n : Nat} {b : Entry V}

theorem arc_bound (E : Route V) (a : Arc V) :
    0 < weights E a ∧ weights E a ≤ ((2 * 3^E.length : Nat) : Int) := by
  have h := Ternary.bias_bound E (Ternary.bounded (p := [a]) (by simp))
  rw [Ternary.bias,cost_single] at h
  refine ⟨Ternary.positive E a,?_⟩
  change Ternary.scale E + Ternary.delta E a ≤ _
  rw [Int.natCast_mul,Int.natCast_pow]
  change Ternary.scale E + Ternary.delta E a ≤ 2 * Ternary.scale E
  unfold Ternary.scale at *
  omega

theorem route_bound (E p : Route V) :
    0 ≤ cost (weights E) p ∧
      cost (weights E) p ≤ ((p.length * (2 * 3^E.length) : Nat) : Int) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    have h := arc_bound E a
    rw [cost_cons,List.length_cons,Nat.succ_mul,Int.natCast_add]
    omega

theorem register_width (E : Route V) (h : p.length ≤ n) :
    (cost (weights E) p).natAbs < 2 ^ width n E.length := by
  obtain ⟨hn,hu⟩ := route_bound E p
  refine Nat.lt_of_le_of_lt ?_ (long_bound n E.length)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ h)
  rw [← Int.ofNat_le,Int.natAbs_of_nonneg hn]
  exact hu

theorem table_width (h : Presentation G E) (hk : k ≤ n)
    (he : (run (network E) s k).table x = some b) :
    b.weight.natAbs < 2 ^ width n E.length := by
  obtain ⟨_,_,hg,_⟩ := network_generated h
  obtain ⟨p,_,hl,rfl⟩ := (run_invariant hg (network_represents h) _ _).sound he
  exact register_width E (hl.trans hk)

theorem offer_width (h : Presentation G E) (hk : k < n)
    (he : (x,b) ∈ expand (network E) (run (network E) s k)) :
    b.weight.natAbs < 2 ^ width n E.length := by
  obtain ⟨_,_,hg,_⟩ := network_generated h
  have hn := network_represents h
  obtain ⟨y,_,e,hy,_,rfl⟩ := (mem_expand hn).mp he
  obtain ⟨p,_,hl,rfl⟩ := (run_invariant hg hn _ _).sound hy
  rw [extend_code]
  exact register_width E (by simp; omega)

/-- The noninstrumented search inspects one directed record per offer.
Consequently it does at most 2m long additions and at most 2m long
comparisons per source, in addition to the common setup. -/
theorem long_operations [Fintype V] (h : Presentation G E) (s : V) (k : Nat) :
    (∑ i ∈ Finset.range k, (expand (network E) (run (network E) s i)).length) ≤
      2 * E.length := by
  obtain ⟨_,_,hg,_⟩ := network_generated h
  have hn := network_represents h
  have he (i : Nat) := expansion_size (run_invariant hg hn s i) (network E)
  simp only [he]
  have hle := disjoint_bound hg hn s k (fun x => (network E x).length)
  rw [← network_volume E]
  exact hle

end RestorableShortestPaths.BFS
