import VFTEmulators.CheckpointTwenty
namespace VFTEmulators.Reject
open Finset VFTEmulators.Inter Chrono FilterFan
open scoped Classical ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] {S : Graph V}
  {d f τ : ℕ} {x y u v z : V}

theorem late {I : Type} [DecidableEq I] {E : Finset I} {T : I → ℕ} {q : ℕ} {a : I}
    (m : a ∈ first E T q) : (E.filter fun i => T i < T a).card < q := by
  let l := byTime E T
  have ord : l.Pairwise (fun a b => T a ≤ T b) :=
    (List.pairwise_mergeSort (le := fun a b => decide (T a ≤ T b))
      (fun _ _ _ h g => decide_eq_true (le_trans (of_decide_eq_true h) (of_decide_eq_true g)))
      (fun a b => by simp [le_total]) E.toList).imp (fun h => of_decide_eq_true h)
  have ha : a ∈ l.take q := List.mem_toFinset.mp m
  rw [← List.take_append_drop q l] at ord
  have sub : E.filter (fun i => T i < T a) ⊂ (l.take q).toFinset := by
    constructor
    · intro i h
      obtain ⟨h,lt⟩ := mem_filter.mp h
      have yes : i ∈ l := List.mem_mergeSort.mpr (mem_toList.mpr h)
      rw [← List.take_append_drop q l] at yes
      exact List.mem_toFinset.mpr ((List.mem_append.mp yes).resolve_right fun hz =>
        lt.not_ge ((List.pairwise_append.mp ord).2.2 a ha i hz))
    exact fun bad => (lt_irrefl _) (mem_filter.mp (bad (List.mem_toFinset.mpr ha))).2
  exact (card_lt_card sub).trans_le ((List.toFinset_card_le _).trans (List.length_take_le ..))

variable (D : View V S 3)
theorem lost {p : Word V} {e : Sym2 V} {uv : V × V}
    (hp : p ∈ Chrono.fresh D τ 2 e uv) (prior : τ ≤ (earlier D τ 2 e uv).card) :
    p ∈ rejected D τ 2 e uv := by
  refine mem_sdiff.mpr ⟨hp,?_⟩
  intro good
  rw [chosen_eq] at good
  have lt := late good
  rw [(mem_filter.mp hp).2,show τ^((2+1)/2) = τ by simp] at lt
  exact lt.not_ge prior

end
end VFTEmulators.Reject
