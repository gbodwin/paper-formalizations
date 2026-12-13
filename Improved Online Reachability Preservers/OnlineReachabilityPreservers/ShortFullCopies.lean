import OnlineReachabilityPreservers.ShortFullWidth

/-! Count only the copies of vertices retained by the first deletion.
Every other vertex accounts for at least one unused slot. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.ShortFull
open Finset Detour Detour.Ledger OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p W h L : ℕ} {rows : Fin p → List (Fin n)} {i j c : Fin p} {x y z : Fin n}

open scoped Sigma.Lex
variable {M : ℕ}

theorem places (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (H : Finset (Fin n)) (inside : ∀ i, ∀ v ∈ rows i, v ∈ H)
    (hn : 0 < n) (tall : 8*n ≤ M) (upper : (∑ i, (rows i).length) ≤ M) :
    let D := 4*M/n
    ∃ A : Finset (ListVertexBlockIndex rows D), 31*A.card ≤ 31*H.card+8*n ∧
      (∑ v ∈ A, (occurrences (fun i => (splitListVertices rows D i).toFinset) v).card) =
        ∑ i, (rows i).length := by
  classical
  intro D
  let V := ListVertexBlockIndex rows D
  let A : Finset V := univ.filter fun c => c.fst ∈ H
  have positive : 0 < D := Nat.div_pos (by omega) hn
  have raw := (regularization_list_counts rows ss (D := D) positive Nat.one_pos).1
  rw [Fintype.card_fin] at raw
  have limit : Fintype.card V ≤ n + M/D :=
    raw.trans (Nat.add_le_add_left (Nat.div_le_div_right upper) _)
  have budget : 31*(M/D) ≤ 8*n := large_average_width_budget hn tall
  have missed : n-H.card ≤ Fintype.card V - A.card := by
    let zero (v : Fin n) : V := ⟨v,⟨0,Nat.succ_pos _⟩⟩
    have sub : (univ \ H).card ≤ ((univ : Finset V) \ A).card := by
      apply card_le_card_of_injOn zero
      · intro v m
        refine mem_sdiff.mpr ⟨mem_univ _,fun bad => (mem_sdiff.mp m).2 (mem_filter.mp bad).2⟩
      intro u _ v _ eq
      exact congrArg Sigma.fst eq
    simpa only [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] using sub
  have fits : A.card ≤ Fintype.card V := card_le_univ A
  refine ⟨A,by omega,?_⟩
  let copies := splitListVertices rows D
  let labels i := (copies i).toFinset
  have sum_eq : (∑ v ∈ A, (occurrences labels v).card) = ∑ i, (labels i).card := by
    rw [← sum_occurrences]
    apply sum_subset (subset_univ A)
    intro v _ miss
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro i m
    have used := List.mem_toFinset.mp ((mem_occurrences (marks := labels)).mp m)
    have on : v.fst ∈ rows i := by
      rw [← splitListVertices_project rows D i]
      exact List.mem_map.mpr ⟨v,used,rfl⟩
    exact miss (mem_filter.mpr ⟨mem_univ _,inside i _ on⟩)
  exact sum_eq.trans (sum_congr rfl fun i _ =>
    (List.toFinset_card_of_nodup (splitListVertices_simple rows D i (ss i))).trans
      (splitListVertices_length rows D i))

end OnlineReachabilityPreservers.ShortFull
