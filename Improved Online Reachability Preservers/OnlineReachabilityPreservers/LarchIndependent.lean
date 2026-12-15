import OnlineReachabilityPreservers.LarchGain

/-! A mixed-size independence bound. No assumptions on how the edges overlap. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Larch
open Finset
variable {V : Type*} [DecidableEq V] {A : Finset V} {F : Finset (Finset V)}

theorem independent (inside : ∀ e ∈ F, e ⊆ A) (pos : ∀ e ∈ F, e.Nonempty) :
    ∃ B ⊆ A, value A F ≤ (B.card : ℝ) ∧ ∀ e ∈ F, ¬ e ⊆ B := by
  induction A using Finset.strongInductionOn generalizing F with
  | _ A ih =>
    by_cases h : A.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨∅,Subset.rfl,by simp [value],fun e he sub => (pos e he).ne_empty
        (subset_empty.mp sub)⟩
    obtain ⟨x,hx,v⟩ := gain inside h
    have next : ∀ e ∈ avoid F x, e ⊆ A.erase x := by
      intro e he
      obtain ⟨m,off⟩ := mem_filter.mp he
      exact subset_erase.mpr ⟨inside _ m,off⟩
    obtain ⟨B,sub,c,ok⟩ := ih (A.erase x) (erase_ssubset hx) next
      (fun _ m => pos _ (mem_filter.mp m).1)
    have off : x ∉ B := fun on => notMem_erase x A (sub on)
    have le := sub.trans (erase_subset x A)
    split at v
    · rename_i iso
      refine ⟨insert x B,insert_subset hx le,?_,?_⟩
      · rw [card_insert_of_notMem off,Nat.cast_add,Nat.cast_one]
        exact v.trans (add_le_add c le_rfl)
      intro e he cut
      have miss : x ∉ e := fun hit => by
        have yes : e ∈ star F x := mem_filter.mpr ⟨he,hit⟩
        simp [iso] at yes
      apply ok e (mem_filter.mpr ⟨he,miss⟩)
      intro y hy
      rcases mem_insert.mp (cut hy) with eq|on
      · exact (miss (eq ▸ hy)).elim
      exact on
    · rw [add_zero] at v
      exact ⟨B,le,v.trans c,fun e he cut =>
        ok e (mem_filter.mpr ⟨he,fun hit => off (cut hit)⟩) cut⟩

end OnlineReachabilityPreservers.Larch
