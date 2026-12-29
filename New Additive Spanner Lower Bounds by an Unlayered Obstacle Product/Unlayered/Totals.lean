import Unlayered.Displacement
namespace Unlayered.Product.Config.MoveCosts
open Grid SimpleGraph Moves
noncomputable section
variable {C : Config} {a : C.Demand} {gap : ℕ} (M : C.MoveCosts a gap)

inductive Amounts : {u v : C.Node} → C.product.Walk u v → List ℝ → List ℝ → Prop
  | stop {u : C.Node} (hu : C.Mark u) : Amounts (.nil : C.product.Walk u u) [] []
  | step {u v w : C.Node} {p : C.product.Walk u v} {q : C.product.Walk v w} {L B : List ℝ}
      (h : IsMove C.Mark p) (hq : Amounts q L B) :
      Amounts (p.append q) (M.delta u v p.edges :: L) (M.debit u v p.edges :: B)

theorem amounts {u v : C.Node} {p : C.product.Walk u v} {L} (h : Cut C.Mark p L) :
    ∃ A B, M.Amounts p A B := by
  induction h with
  | stop hu => exact ⟨_,_,.stop hu⟩
  | step h _ ih =>
    obtain ⟨_,_,hq⟩ := ih
    exact ⟨_,_,.step h hq⟩

theorem summation {u v : C.Node} {p : C.product.Walk u v} {A B} (h : M.Amounts p A B) :
    A.sum = M.delta u v p.edges ∧ B.sum = M.debit u v p.edges := by
  induction h with
  | stop hu => simp [delta,debit]
  | @step u v w p q L B _ _ ih =>
    rw [List.sum_cons,List.sum_cons,ih.1,ih.2,Walk.edges_append,M.add_debit u v w]
    refine ⟨?_,rfl⟩
    rw [delta,delta,delta,List.length_append,Nat.cast_add]
    ring

/-- Propositions 2 and 3 for an actual decomposition of the competing path. -/
theorem totals (p : C.product.Walk (C.pair a).1 (C.pair a).2) :
    ∃ A B, M.Amounts p A B ∧ A.sum = (p.length : ℝ) - (C.path a).length ∧ B.sum = A.sum := by
  obtain ⟨_,hc⟩ := cuts p (C.port_mark ..) (C.port_mark ..)
  obtain ⟨A,B,h⟩ := M.amounts hc
  obtain ⟨ha,hb⟩ := M.summation h
  rw [delta,M.start,M.finish,sub_zero,Walk.length_edges] at ha
  rw [M.total] at hb
  rw [(C.path_spec a).1]
  exact ⟨A,B,h,ha,hb.trans ha.symm⟩
end
end Unlayered.Product.Config.MoveCosts
