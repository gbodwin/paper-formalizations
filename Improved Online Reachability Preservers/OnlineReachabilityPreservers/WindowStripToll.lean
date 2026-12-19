import OnlineReachabilityPreservers.WindowStripCut
import OnlineReachabilityPreservers.Bridges

/-! A short chain and the river pay the same boundary weight. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowStrip
open Finset
variable {n limit d : ℕ} {V I : Type*}

namespace Field
variable {p : Field n limit d} {k : ℕ} {x y : Label n limit d} {a : ℤ}

private theorem reverse_eval (p : Field n limit d) (w : Word n d) :
    ∃ v : Word n d, v.length = w.length ∧
      ∀ z, p.model.eval v (p.model.eval w z) = z := by
  induction w with
  | nil => exact ⟨[],rfl,fun _ => rfl⟩
  | cons b w ih =>
    obtain ⟨v,eq,rev⟩ := ih
    refine ⟨v++[(b.1,-b.2)],by simp [eq],fun z => ?_⟩
    have e : p.model.eval (v++[(b.1,-b.2)]) = p.model.eval v * p.lift b.1 (-b.2) := by
      simp [Model.eval,model]
    rw [e,Model.cons]
    change p.model.eval v ((p.lift b.1 (-b.2) * p.lift b.1 b.2) (p.model.eval w z)) = z
    rw [← p.lift_add,neg_add_cancel,p.lift_zero]
    exact rev z

theorem Pay.reverse (h : p.Pay k x y a) : p.Pay k y x (-a) := by
  obtain ⟨w,le,move⟩ := h
  obtain ⟨v,eq,rev⟩ := reverse_eval p w
  refine ⟨v,eq.trans_le le,fun t => ?_⟩
  have back := rev (x,t + -a)
  rw [move,show t + -a + a = t by omega] at back
  exact back

theorem Pay.equal [Nontrivial (ZMod d)] {m : ℕ} {b : ℤ}
    (h : p.Pay k x y a) (e : p.Pay m x y b) (short : k+m ≤ limit) : a = b := by
  have := (h.trans e.reverse).zero short
  omega

theorem chain {m r : ℕ} (v : Fin (m+1) → Label n limit d) (cost : Fin m → ℤ)
    (steps : ∀ i, p.Pay r (v i.castSucc) (v i.succ) (cost i)) :
    p.Pay (m*r) (v 0) (v (Fin.last m)) (∑ i, cost i) := by
  induction m with
  | zero =>
    simpa using Pay.trivial p (v 0)
  | succ m ih =>
    have first := ih (fun i => v i.castSucc) (fun i => cost i.castSucc)
      (fun i => by simpa using steps i.castSucc)
    rw [Nat.succ_mul,Fin.sum_univ_castSucc]
    exact first.trans (steps (Fin.last _))

theorem bridge [Nontrivial (ZMod d)] {k r : ℕ} {rel : I → V → V → Prop}
    (b : Bridge rel k) (label : V → Label n limit d) (fee : I → V → V → ℤ)
    (step : ∀ i x y, rel i x y → p.Pay r (label x) (label y) (fee i x y))
    (short : (k+2)*r ≤ limit) :
    (∑ i, fee (b.arc i) (b.vertex i.castSucc) (b.vertex i.succ)) =
      fee b.river (b.vertex 0) (b.vertex (Fin.last _)) := by
  have path := chain (label ∘ b.vertex)
    (fun i => fee (b.arc i) (b.vertex i.castSucc) (b.vertex i.succ))
    (fun i => step _ _ _ (b.arcStep i))
  exact path.equal (step _ _ _ b.riverStep) (by rwa [← Nat.succ_mul])

end Field
end OnlineReachabilityPreservers.WindowStrip
