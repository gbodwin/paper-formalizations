import OnlineReachabilityPreservers.TwinHalfCount

/-! At a fixed key, order records by their first row. The greatest
first row has a reserve that meets every other record. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Crown
open Finset Ledger
variable {T K : Type*} [Fintype T] [Fintype K] [DecidableEq K] {p h : ℕ}

omit [Fintype T] [Fintype K] [DecidableEq K] in
theorem conflict (key : T → K) (label : K → Fin p) (i j : T → Fin p)
    (A C : T → Finset (Fin p))
    (form : ∀ t, A t = {i t,j t,label (key t)})
    (off : ∀ t, Disjoint (A t) (C t))
    (below : ∀ t r, r ∈ C t → r < i t) (next : ∀ t, i t < j t)
    (unique : ∀ f t u, See f (A t) (C t) → See f (A u) (C u) → key t = key u → t = u)
    (t u) (same : key t = key u) (le : i t ≤ i u) (ne : t ≠ u) :
    i t ∈ C u ∨ j t ∈ C u := by
  classical
  by_contra! miss
  have marked : label (key u) ∉ C u :=
    fun m => disjoint_left.mp (off u) (by simp [form]) m
  have tu : Disjoint (A t) (C u) := by simp [form,same,miss.1,miss.2,marked]
  have ut : Disjoint (A u) (C t) := by
    have a : i u ∉ C t := fun m => le.not_gt (below t _ m)
    have b : j u ∉ C t := fun m => (le.trans (next u).le).not_gt (below t _ m)
    have c : label (key t) ∉ C t :=
      fun m => disjoint_left.mp (off t) (by simp [form]) m
    simp [form,← same,a,b,c]
  let f : Fin p → Fin 2 := fun r => if r ∈ A t ∪ A u then 1 else 0
  have dark {r} (no : r ∉ A t) (other : r ∉ A u) : f r = 0 := by simp [f,no,other]
  have left : See f (A t) (C t) :=
    ⟨fun r m => by simp [f,m],fun r m => dark (fun k => disjoint_left.mp (off t) k m)
      (fun k => disjoint_left.mp ut k m)⟩
  have right : See f (A u) (C u) :=
    ⟨fun r m => by simp [f,m],fun r m => dark (fun k => disjoint_left.mp tu k m)
      (fun k => disjoint_left.mp (off u) k m)⟩
  exact ne (unique f t u left right same)

theorem keys (key : T → K) (i j : T → Fin p) (C : T → Finset (Fin p))
    (few : ∀ t, (C t).card ≤ h)
    (hit : ∀ t u, key t = key u → i t ≤ i u → t ≠ u → i t ∈ C u ∨ j t ∈ C u)
    (second : ∀ t u, key t = key u → j t = j u → t = u)
    (cross : ∀ t u, key t = key u → i t ≠ j u)
    (below : ∀ t r, r ∈ C t → r < i t) (next : ∀ t, i t < j t) :
    Fintype.card T ≤ (h+1)*Fintype.card K := by
  classical
  rw [← card_univ,card_eq_sum_card_fiberwise (f := key) (t := univ) (fun _ _ => mem_univ _),mul_comm]
  have first (t u) (same : key t = key u) (eq : i t = i u) : t = u := by
    by_contra ne
    rcases hit t u same eq.le ne with k|k
    · exact (below u _ k).ne eq
    exact (next t).not_ge ((below u _ k).le.trans eq.ge)
  have each (a : K) (_ : a ∈ univ) : (univ.filter fun t => key t = a).card ≤ h+1 := by
    let s := univ.filter fun t => key t = a
    by_cases ne : s.Nonempty
    · obtain ⟨u,m,best⟩ := exists_max_image s i ne
      let code (t : T) := if i t ∈ C u then i t else j t
      have bound : s.card ≤ (insert (j u) (C u)).card := by
        apply card_le_card_of_injOn code
        · intro t mt
          by_cases e : t = u
          · subst t
            have self : i u ∉ C u := fun k => (below u _ k).ne rfl
            simp [code,self]
          have h := hit t u ((mem_filter.mp mt).2.trans (mem_filter.mp m).2.symm) (best t mt) e
          apply mem_insert_of_mem
          unfold code
          split
          · assumption
          exact h.resolve_left (by assumption)
        intro t mt v mv eq
        have same := (mem_filter.mp mt).2.trans (mem_filter.mp mv).2.symm
        unfold code at eq
        split at eq <;> split at eq
        · exact first _ _ same eq
        · exact (cross _ _ same eq).elim
        · exact (cross _ _ same.symm eq.symm).elim
        exact second _ _ same eq
      exact bound.trans ((card_insert_le ..).trans (Nat.succ_le_succ (few u)))
    change s.card ≤ h+1
    rw [not_nonempty_iff_eq_empty.mp ne]
    simp
  simpa using sum_le_sum each

end OnlineReachabilityPreservers.Detour.Crown
