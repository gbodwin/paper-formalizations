import OnlineReachabilityPreservers.TangleCover

/-! Intercepting hazardous walks suffices for the disjoint split lemma. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Dapple
open Finset Raffle Tangle
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {V I Ω T : Type*} [DecidableEq V] [Fintype V] [Fintype I] [LinearOrder I]
  {q : I → ℕ} {c : ∀ i, Ω → Fin (q i)} {rows : I → List V}
  {F : T → List (Step I V)} {j : T → I} {x : T → V} {k : ℕ} {R : I → I → Prop}
  (Z : I → Finset V) (f : V → Ω)

theorem legal (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (plan : Cover rows k R F j x) (ok : Refines R c)
    (away : ∀ t, x t ∈ Z (j t) → event c (F t) f ≠ 1) :
    HalfBridgeFree (Before (pieces rows Z c f)) k := by
  let G := listPiecePrecedenceGraph (pieces rows Z c f)
  let J := Σₗ i, Fin (q i)
  have lift {s : J} {a b} (step : Before (pieces rows Z c f) s a b) :
      Before rows s.fst a b := listBefore_of_sublist (paths := fun p : J => rows p.fst)
        (cut := pieces rows Z c f) (i := s) (ss s.fst) List.filter_sublist step
  have edgewise {a b} (h : Edge G a b) :
      ∃ i, Before rows i a b ∧ a ∈ Z i ∧ b ∈ Z i ∧ c i (f a) = c i (f b) := by
    obtain ⟨s,e⟩ := listPiecePrecedenceGraph_edge.mp h
    obtain ⟨za,ha⟩ := mem Z f e.1
    have same := ha.trans (mem Z f e.2.1).2.symm
    exact ⟨s.fst,lift e,za,(mem Z f e.2.1).1,same⟩
  have eq {s t : J} {a b} (h : s.fst = t.fst)
      (sa : a ∈ pieces rows Z c f s) (tb : b ∈ pieces rows Z c f t)
      (same : c s.fst (f b) = c s.fst (f a)) : s = t := by
    obtain ⟨i,d⟩ := s
    obtain ⟨l,e⟩ := t
    change i = l at h
    subst l
    exact congrArg (fun v => (⟨i,v⟩ : J)) ((mem Z f sa).2.symm.trans
      (same.symm.trans (mem Z f tb).2))
  have arrival : Monotone (fun i : J => i.fst) := by
    intro i j h
    rcases Sigma.Lex.le_def.mp h with before | ⟨same,_⟩
    · exact before.le
    · exact same.le
  refine halfBridgeFree_of_disjoint_split_of_no_backward_returns G id free
    (fun s : J => s.fst) arrival (fun _ _ _ h => lift h)
    (fun i _ _ e => listPiecePrecedenceGraph_edge.mpr ⟨i,e⟩)
    (fun _ _ _ diff h a b => diff (eq h a b rfl)) ?_
  intro s t a b diff h sa tb ab back
  obtain ⟨es,w,l,hit,all⟩ := trace (fun _ _ e => edgewise e) back
  change s.fst = t.fst at h
  have zb : b ∈ Z s.fst := by rw [h];exact (mem Z f tb).1
  obtain ⟨p,path,simple,sub⟩ := shorten w
  exact diff (eq h sa tb (intercept plan ok away ab path simple (sub.length_le.trans l)
    (fun e m => hit e (sub.subset m)) (mem Z f sa).1 zb (fun e m => all e (sub.subset m))))

end OnlineReachabilityPreservers.Dapple
