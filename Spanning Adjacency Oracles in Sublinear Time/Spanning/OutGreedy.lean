import Spanning.Amplify

namespace Spanning.Out
open Finset
variable {V : Type} [DecidableEq V] {G : Graph V}

def sweep (s : State V) : List (V × V) → State V
| [] => s
| e::es => sweep (if s.label e.1 = s.label e.2 then s else s.merge e) es

theorem sweep_ok {s : State V} (h : s.Built G) (xs : List (V × V))
    (sub : ∀ e ∈ xs, e ∈ G) :
    let t := sweep s xs
    t.Built G ∧ (∀ x y, s.label x = s.label y → t.label x = t.label y) ∧
      ∀ e ∈ xs, t.label e.1 = t.label e.2 := by
  induction xs generalizing s with
  | nil => exact ⟨h,fun _ _ => id,by simp⟩
  | cons e es ih =>
    let u := if s.label e.1 = s.label e.2 then s else s.merge e
    have step : u.Built G ∧ (∀ x y, s.label x = s.label y → u.label x = u.label y) ∧
        u.label e.1 = u.label e.2 := by
      unfold u
      split
      · exact ⟨h,fun _ _ => id,by assumption⟩
      · exact ⟨.add h (sub e List.mem_cons_self) (by assumption),
          fun _ _ => State.merge_coarser _ _,by simp [State.merge]⟩
    obtain ⟨a,b,c⟩ := ih step.1 (fun f hf => sub f (List.mem_cons_of_mem _ hf))
    refine ⟨a,fun x y r => b x y (step.2.1 x y r),?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl|m
    · exact b _ _ step.2.2
    · exact c f m

theorem sweep_spans (xs : List (V × V)) :
    let t := sweep State.start xs
    t.Built xs.toFinset ∧ Spans xs.toFinset t.saved := by
  obtain ⟨h,_,a⟩ := sweep_ok (G := xs.toFinset) .init xs
    (fun _ he => List.mem_toFinset.mpr he)
  exact ⟨h,spans_of_edges h.subset fun e he => h.sound _ _ (a e (List.mem_toFinset.mp he))⟩

open Classical in
theorem sweep_graph [Fintype V] (xs : List (V × V)) (sub : xs.toFinset ⊆ G) :
    let t := sweep State.start xs
    Spans G (State.output G t) ∧
    (State.output G t).card ≤ Fintype.card V - 1 + (crossing G xs.toFinset).card := by
  obtain ⟨a,s⟩ := sweep_spans xs
  let t := sweep State.start xs
  have incl : State.output G t ⊆ t.saved ∪ crossing G xs.toFinset := by
    intro e he
    obtain ⟨eg,yes|ne⟩ := State.mem_output.mp he
    · exact mem_union_left _ yes
    · exact mem_union_right _ (mem_filter.mpr ⟨eg,
        fun r => ne (same_root a ((s.2 _ _).mp r))⟩)
  exact ⟨State.lemma_2_4 (built_mono sub a),
    (card_le_card incl).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right a.forest_bound _))⟩

end Spanning.Out
