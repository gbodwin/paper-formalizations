import OnlineReachabilityPreservers.HingeProjection
import OnlineReachabilityPreservers.DappleSplit

/-! Test the path split on the original vertex set, even after making
vertex copies. A backward walk can be shortened after projection. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Hinge
open Finset Raffle Tangle
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {V W I Ω T : Type*} [DecidableEq V] [Fintype V] [DecidableEq W] [Fintype I] [LinearOrder I]
  {q : I → ℕ} {c : ∀ i, Ω → Fin (q i)} {rows : I → List V}
  {F : T → List (Step I V)} {j : T → I} {x : T → V} {k : ℕ} {R : I → I → Prop}
  (Z : I → Finset V) (f : V → Ω)

theorem layer
    (plan : Tangle.Cover rows k R F j x) (ok : Refines R c)
    (away : ∀ t, x t ∈ Z (j t) → event c (F t) f ≠ 1)
    (copies : I → List W) (free : HalfBridgeFree (Before copies) k) (proj : W → V)
    (le : ∀ ⦃i u v⦄, Before copies i u v → Before rows i (proj u) (proj v))
    (out : (Σₗ i, Fin (q i)) → List W)
    (sub : ∀ ⦃s u v⦄, Before out s u v → Before copies s.fst u v)
    (placed : ∀ ⦃s u⦄, u ∈ out s → proj u ∈ Z s.fst ∧ c s.fst (f (proj u)) = s.snd) :
    HalfBridgeFree (Before out) k := by
  classical
  let G : Arcs V := univ.filter fun e => ∃ i, Before rows i e.1 e.2 ∧
    e.1 ∈ Z i ∧ e.2 ∈ Z i ∧ c i (f e.1) = c i (f e.2)
  let J := Σₗ i, Fin (q i)
  have edgewise {a b} (h : Edge G a b) :
      ∃ i, Before rows i a b ∧ a ∈ Z i ∧ b ∈ Z i ∧ c i (f a) = c i (f b) :=
    (mem_filter.mp h).2
  have eq {s t : J} {a b} (h : s.fst = t.fst)
      (sa : a ∈ out s) (tb : b ∈ out t)
      (same : c s.fst (f (proj b)) = c s.fst (f (proj a))) : s = t := by
    obtain ⟨i,d⟩ := s
    obtain ⟨l,e⟩ := t
    change i = l at h
    subst l
    exact congrArg (fun v => (⟨i,v⟩ : J)) ((placed sa).2.symm.trans
      (same.symm.trans (placed tb).2))
  have arrival : Monotone (fun i : J => i.fst) := by
    intro i j h
    rcases Sigma.Lex.le_def.mp h with before | ⟨same,_⟩
    · exact before.le
    · exact same.le
  refine halfBridgeFree_of_disjoint_split_of_no_backward_returns G proj free
    (fun s : J => s.fst) arrival (fun _ _ _ h => sub h) ?_
    (fun _ _ _ diff h a b => diff (eq h a b rfl)) ?_
  · intro s a b e
    exact mem_filter.mpr ⟨mem_univ _,s.fst,le (sub e),(placed e.1).1,(placed e.2.1).1,
      (placed e.1).2.trans (placed e.2.1).2.symm⟩
  intro s t a b diff h sa tb ab back
  obtain ⟨es,w,l,hit,all⟩ := trace (fun _ _ e => edgewise e) back
  change s.fst = t.fst at h
  have zb : proj b ∈ Z s.fst := by rw [h];exact (placed tb).1
  obtain ⟨p,path,simple,short⟩ := shorten w
  exact diff (eq h sa tb (Tangle.intercept plan ok away (le ab) path simple (short.length_le.trans l)
    (fun e m => hit e (short.subset m)) (placed sa).1 zb (fun e m => all e (short.subset m))))

end OnlineReachabilityPreservers.Hinge
