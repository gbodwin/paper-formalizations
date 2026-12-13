import OnlineReachabilityPreservers.WindowArcSpan

/-! An additional restriction on the remaining maximizers in Lemma 23 at six. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.LastArc
open Finset Detour OrderedExpansion NarrowBudget HalfCrossing AllCrossings
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Fin p → List (Fin n)}
  {i j a c b : Fin p} {x y z w u v t m : Fin n}
open Comparison RowBand
variable {d b B C r : ℕ}

/-- Recompute the block width at each choice of ordered sublists.
No constraint is imposed on how the ranks are chosen. -/
def Expensive (original : Family n p) (r d B : ℕ) : Prop :=
  ∀ src : Family n p, (∀ i, (src i).Sublist (original i)) → mass original ≤ r*mass src →
    ∀ Q, ¬ WindowTest src (r*d) B Q

theorem long_limit (h : Expensive rows r d B)
    (part : ∀ i, (src i).Sublist (rows i)) (large : mass rows ≤ r*mass src) :
    r * ∑ i, (longStarts src (mass src/p) d i).card < mass src := by
  by_contra! many
  obtain ⟨Q,good⟩ := long_test many
  exact h src part large Q ⟨good.1,good.2.trans (Nat.mul_le_mul_right _ (Nat.zero_le B))⟩

theorem window_alternative (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (pos : 0 < mass rows) (r d B : ℕ) :
    Flat n p 6 (mass rows) (r*(4*windowCost (r*d) B)) ∨ Expensive rows r d B := by
  classical
  by_cases yes : Expensive rows r d B
  · exact .inr yes
  unfold Expensive at yes
  push Not at yes
  obtain ⟨src,part,large,Q,good⟩ := yes
  have positive : 0 < mass src := Nat.pos_of_mul_pos_left (pos.trans_le large)
  have small := window_indexed (fun i => (part i).nodup (ss i))
    (localOrderAdmissible_of_sublist (half:=true) ss part free) hn hp positive good
  obtain ⟨v,hv,q,hq,l,qp,lp,bound,witness⟩ := small.flat positive
  refine .inl ⟨v,hv,q,hq,l,qp,lp,?_,witness⟩
  rw [mul_assoc]
  exact large.trans (Nat.mul_le_mul_left _ bound)

def WindowRemaining (b r d B C : ℕ) : Prop :=
  ∀ ⦃n p : ℕ⦄, 0 < n → 0 < p → ∀ original : Family n p,
    LiteralHalf 6 original → HalfMaximum n p 6 (mass original) → Hard original 6 b r →
    (∃ src rows, Stage original src rows) →
    (∀ src rows, Stage original src rows → Thick original src rows b r) →
    Expensive original r d B → Flat n p 6 (mass original) C

theorem window_iff (b r d B : ℕ) :
    (∃ C, LastArc.Test b r C) ↔ ∃ C, WindowRemaining b r d B C := by
  constructor
  · rintro ⟨C,h⟩
    exact ⟨C,fun _ _ hn hp rows lit top hard some thick _ => h hn hp rows lit top hard some thick⟩
  rintro ⟨C,h⟩
  refine ⟨max C (r*(4*windowCost (r*d) B)),?_⟩
  intro n p hn hp rows lit top hard some thick
  have pos : 0 < mass rows := by have := hard.1.1; omega
  rcases window_alternative (fun i => (lit.2.1 i).2) lit.2.2 hn hp pos r d B with done|bad
  · exact done.weaken (le_max_right ..)
  exact (h hn hp rows lit top hard some thick bad).weaken (le_max_left ..)

theorem window_literal_iff (pb : 0 < b) (r d B : ℕ) :
    (∃ C, Literal 6 C) ↔ ∃ C, WindowRemaining b r d B C :=
  (LastArc.literal_iff pb r).trans (window_iff ..)

theorem window_indexed_iff (pb : 0 < b) (r d B : ℕ) :
    (∃ C, Indexed 6 C) ↔ ∃ C, WindowRemaining b r d B C :=
  (LastArc.indexed_iff pb r).trans (window_iff ..)

end OnlineReachabilityPreservers.LastArc
