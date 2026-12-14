import OnlineReachabilityPreservers.HingeCopies

/-! The mass after the first selection is counted at the vertices.
Splitting paths then never increases a copy's degree. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Hinge
open Finset Raffle Tangle SharedBins
open scoped Sigma.Lex
variable {I V Ω Λ : Type*} [LinearOrder I] [DecidableEq V] [Fintype I]
  {q : V → ℕ} {r : I → ℕ} (rows : I → List V)
  (Z : V → Finset I) (c : ∀ v, Ω → Fin (q v)) (f : I → Ω)
  (Y : I → Finset V) (b : ∀ i, Λ → Fin (r i)) (g : V → Λ)

theorem degree (u : Σ v, Fin (q v)) :
    (occurrences (fun s => (joint rows Z c f Y b g s).toFinset) u).card ≤
      load (Z u.1) (c u.1 ∘ f) u.2 := by
  refine card_le_card_of_injOn (fun s : Σₗ i, Fin (r i) => s.fst) ?_ ?_
  · intro s m
    have on := List.mem_toFinset.mp (mem_filter.mp m).2
    obtain ⟨keep,paint⟩ := copy_mem rows Z c f ((under rows Z c f Y b g s).subset on)
    exact mem_filter.mpr ⟨keep,paint.symm⟩
  · intro s m t h eq
    have a := (joint_mem rows Z c f Y b g (List.mem_toFinset.mp (mem_filter.mp m).2)).2
    have d := (joint_mem rows Z c f Y b g (List.mem_toFinset.mp (mem_filter.mp h).2)).2
    obtain ⟨i,z⟩ := s
    obtain ⟨l,w⟩ := t
    change i = l at eq
    subst l
    exact congrArg (fun y => (⟨i,y⟩ : Σₗ i, Fin (r i))) (a.symm.trans d)

variable [Fintype V]

theorem trim_mass (ss : ∀ i, (rows i).Nodup)
    (sub : ∀ v, Z v ⊆ occurrences (fun i => (rows i).toFinset) v) :
    (∑ i, (trim rows Z i).length) = ∑ v, (Z v).card := by
  have eq (v) : occurrences (fun i => (trim rows Z i).toFinset) v = Z v := by
    ext i
    rw [mem_occurrences,List.mem_toFinset,trim,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (mem_filter.mp (sub v h)).2,h⟩⟩
  have nd i : (trim rows Z i).Nodup := List.filter_sublist.nodup (ss i)
  simpa only [eq,List.toFinset_card_of_nodup (nd _)] using
    (sum_occurrences (fun i => (trim rows Z i).toFinset)).symm

end OnlineReachabilityPreservers.Hinge
