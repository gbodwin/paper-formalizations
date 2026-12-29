import ReachabilityPreservers.SparseCompact
namespace ReachabilityPreservers.MDGC.Sparse
open Finset
variable {V : Type*} [LinearOrder V]

def cells (s : List (Row V)) := (s.map (fun r => 1+r.rhs.length)).sum

omit [LinearOrder V] in
theorem cell_bound (s : List (Row V)) (h : ∀ r ∈ s, r.rhs.length ≤ 2) :
    cells s ≤ 3*s.length := by
  induction s with
  | nil => simp [cells]
  | cons r s i =>
    rw [List.forall_mem_cons] at h
    have u := i h.2
    have v := h.1
    rw [List.length_cons]
    change 1 + r.rhs.length + cells s ≤ _
    omega

theorem pair_size (t : Tree V) (p : V × V) :
    (pair t p).length ≤ 4*size t + 2 ∧ ∀ r ∈ pair t p, r.rhs.length ≤ 2 := by
  obtain ⟨b,m⟩ := block_size (p,false) [] none t
  obtain ⟨c,n⟩ := block_size (p,true) [] none t
  rw [pair,List.length_cons,List.length_cons,List.length_append,List.forall_mem_cons,
    List.forall_mem_cons,List.forall_mem_append]
  exact ⟨by omega,by simp,by simp,m,n⟩

theorem batch_size (t : Tree V) (s : List (V × V)) :
    (s.flatMap (pair t)).length ≤ s.length*(4*size t + 2) ∧
      ∀ r ∈ s.flatMap (pair t), r.rhs.length ≤ 2 := by
  induction s with
  | nil => simp
  | cons p s i =>
    obtain ⟨b,m⟩ := pair_size t p
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,List.forall_mem_append]
    exact ⟨by omega,m,i.2⟩

variable [Fintype V]

def scale (t : Tree V) (Q : Graph V) := 2*size t + Q.card*(4*size t + 2)

theorem counts (t : Tree V) (Q : Graph V) :
    (rows t Q).length ≤ scale t Q + 1 ∧
    cells (rows t Q) ≤ 3*scale t Q + (Q.card+1) ∧
    ∀ r ∈ localRows t Q, r.rhs.length ≤ 2 := by
  obtain ⟨b,m⟩ := box_size [] none t
  obtain ⟨c,n⟩ := batch_size t (Network.edges Q)
  have e := (Sep.listing Q).2.2
  rw [e] at c
  have h : ∀ r ∈ localRows t Q, r.rhs.length ≤ 2 := by
    rw [localRows,List.forall_mem_append]
    exact ⟨m,n⟩
  have w : (localRows t Q).length ≤ scale t Q := by
    rw [localRows,List.length_append]
    exact Nat.add_le_add b c
  have z := cell_bound _ h
  refine ⟨Nat.succ_le_succ w,?_,h⟩
  change 1+((Network.edges Q).map Term.paid).length + cells (localRows t Q) ≤ _
  rw [List.length_map,e]
  omega
end ReachabilityPreservers.MDGC.Sparse
