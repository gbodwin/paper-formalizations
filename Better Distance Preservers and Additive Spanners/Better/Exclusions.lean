import Better.DesignedRate
namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {a b D E K F Q₀ Z : ℕ}
  {I : Initial G H a b D E K F Q₀ Z} {c : V} {P : Ledger V} {W : OrderPlan I}

theorem Generated.first_origin (run : Generated I W P) (hc : c ∈ I.C)
    (first : ∀ d ∈ I.C, W.key d ≤ W.key c → d = c) :
    innerPairs I P c = ∅ := by
  obtain ⟨U,orig,_,cnt⟩ := run.packing hc
  have empty : U = ∅ := eq_empty_of_forall_notMem fun d hd =>
    orig.avoid hc ((first d (orig.1 hd) (orig.2.1 d hd)) ▸ hd)
  exact card_eq_zero.mp (Nat.eq_zero_of_le_zero (by rwa [empty,card_empty] at cnt))

theorem Generated.first_long (run : Generated I W P) (hc : c ∈ I.C)
    (first : ∀ d ∈ I.C, W.key d ≤ W.key c → d = c) {p : V × V} (mem : p ∈ P c) :
    G.edist c p.2 = ↑(2*I.R c : ℕ) ∧ ↑(I.R c) ≤ G.edist p.1 p.2 := by
  have out : ↑(2*I.R c : ℕ) ≤ G.edist c p.2 := by
    apply le_of_not_gt
    intro h
    have m : p ∈ innerPairs I P c := inner_mem.mpr ⟨mem,h⟩
    rw [run.first_origin hc first] at m
    exact notMem_empty _ m
  obtain ⟨n,w,eq,inBall⟩ := (run.valid c p mem).2
  have e := inBall n le_rfl
  rw [w.last] at e
  refine ⟨le_antisymm (in_ball.mp e) out,?_⟩
  have d := out.trans ((G.edist_triangle (v := p.1)).trans
    (add_le_add (in_ball.mp (run.core mem).1) eq.le))
  rw [← Nat.cast_add,ENat.natCast_le_natCast] at d
  rw [eq,ENat.natCast_le_natCast]
  omega

/-- The two earlier examples use exactly t¹⁰ demands. At their specified
scale the balanced completion cannot issue so many tickets to one center,
even if every priority is tied. -/
theorem old_scale_cap {t : ℕ} (pos : 0 < t) (size : Fintype.card V = t^27)
    {J : Initial G H a (2*t^3) D (t^2) K F (2*t^3*t^2) ((2*t^3)^2*t^2)}
    {plan : OrderPlan J} (run : Generated J plan P) (v : V) :
    32*(P v).card ≤ t^10 ∧ (P v).card < t^10 := by
  have cost := (run.credit (by positivity) (by positivity) v).trans (card_le_univ _)
  rw [size] at cost
  have bound : 32*(P v).card ≤ t^10 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < t^17 by positivity)
    calc
      _ = (P v).card*((2*t^3)^3*((2*t^3)^2*t^2)) := by ring
      _ ≤ t^27 := (Nat.le_add_right _ _).trans cost
      _ = _ := by ring
  have : 0 < t^10 := by positivity
  exact ⟨bound,by omega⟩

end Better.Balls
