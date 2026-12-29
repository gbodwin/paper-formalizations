import Restoration.Broad
import Restoration.EndToEnd

namespace Restoration.Ordered
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq E] {G : Graph V E} {F D : Finset E}
  {p : Path G} {r f : ℕ}

/-- Page 4 uses r = f' and counts nonfinal pieces. The longest prefix
here is unrestricted, as required by Definition 1. Minimum witnesses
are selected without requiring containment in the original failures. -/
theorem overview (v : p.Valid F 0 p.n) (unit : UnitWeights G) (lim : F.card ≤ f)
    (hr : r ≤ f) :
    ∃ g : Greedy (p.Replacement r) p.n 0 0, g.m*r ≤ 9*f ∧
      ∀ i ≤ g.m, ∃ A, A.card ≤ r ∧ p.Certified F A (g.cut i) (g.cut (i+1)) ∧
        ∀ T, p.Valid T (g.cut i) (g.cut (i+1)) → A.card ≤ T.card := by
  have un : (0 : ℕ) = 0 → UnitWeights G := fun _ => unit
  obtain ⟨g⟩ := Greedy.exact_exists v r (Nat.zero_le 1) un
  let B := Greedy.intervals p g (Nat.zero_le 1) un
  have pay : (g.m-1)*(r+1) ≤ 8*f :=
    (B.adjacencies v (Greedy.skip_lb un) r
      (fun s _ hi => g.exact_charge v (Nat.zero_le 1) un s hi)).trans
        (Nat.mul_le_mul_left _ lim)
  refine ⟨g,?_,?_⟩
  · have cost := (Nat.mul_le_mul_left (g.m-1) (Nat.le_succ r)).trans pay
    have edge := Nat.mul_le_mul_right r (show g.m ≤ (g.m-1)+1 by omega)
    rw [Nat.add_mul,Nat.one_mul] at edge
    omega
  · intro i hi
    have ok : p.Replacement r (g.cut i) (g.cut (i+1)) := by
      rcases lt_or_eq_of_le hi with lt | eq
      · simpa using g.pass i lt
      · rw [eq,g.finish]
        exact g.final
    obtain ⟨S,le,hs⟩ := ok
    have top := (g.mono (Nat.succ_le_succ hi)).trans_eq g.finish
    have sub := v.sub (Nat.zero_le _) (g.mono (Nat.le_succ i)) top le_rfl
    obtain ⟨A,ha,best⟩ := sub.minimum
    exact ⟨A,(best S hs).trans le,sub.min_certified ha best,best⟩

variable [DecidableEq V] [Fintype V] [Fintype E]

/-- Every row, including a minimum witness outside F, computes the exact
neighborhood of §4.2. There is no assumption on the row set D. -/
def allRows (G : Graph V E) (F : Finset E) (x y : V) (d : ℝ) (e : E) :=
  F.filter fun b => below (formula G F x y e b) d

theorem allRows_eq (G : Graph V E) (F : Finset E) (x y : V) (d : ℝ) :
    allRows G F x y d = neighbors G F x y d := by
  funext e
  ext b
  rw [allRows,mem_filter,mem_neighbors]
  exact ⟨fun h => (criterion h.1 _ _ _ _).mpr h.2,fun h => ⟨h.1,(criterion h.1 _ _ _ _).mp h⟩⟩

/-- On every actual Algorithm 1 input the restricted matrices agree
as functions, including outside D. This works in either direction. -/
theorem algorithm1 (sub : D ⊆ F) (x y : V) (d : ℝ) :
    Work.restrictRows D (allRows G F x y d) = Work.restrictRows D (Work.row G F x y d) ∧
    (∑ e ∈ D, ∑ b ∈ F, (formula G F x y e b).2) ≤
      ∑ e ∈ D, ∑ b ∈ F, (Work.entry G F x y d e b).2 := by
  constructor
  · funext e
    unfold Work.restrictRows
    split
    · next h => exact active_row (sub h) _ _ _
    · rfl
  · exact sum_le_sum fun _ he => sum_le_sum fun _ hb => (active_entry hb (sub he) x y d).2

/-- In a certificate returned by Algorithm 1 both sets of neighbors
can equivalently be computed by the general formula. -/
theorem certificates {B : Work.Matching} (C : Work.Cited E B)
    {x y : V} {d : ℝ} (h : Bound G F x y d) :
    let z := Work.reduce C G F x y d
    z.1 ⊆ F ∧ Bound G z.1 x y d ∧ Saturates z.1 (allRows G F x y d) ∧
      Saturates z.1 (allRows G F y x d) ∧
      z.2 ≤ envelope (Work.price B (Fintype.card V) (Fintype.card E) F.card) F.card := by
  rw [allRows_eq,allRows_eq]
  exact Work.reduction24 C h

end
end Restoration.Ordered

