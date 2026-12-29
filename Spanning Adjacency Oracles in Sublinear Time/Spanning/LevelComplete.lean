import Spanning.LevelMachine

namespace Spanning.Levels
open Finset
variable {n k j p : ℕ} {I : Input n} {K : Type} [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] [FloorSemiring K] {ρ r : K}

def totalLimit (I : Input n) (k j : ℕ) (ρ : K) :=
  (((k:K)+1)*n+((k:K)+1)*(n+4*j*I.graph.card/ρ))*
    (priceFactor n j+(260+50*height n))

theorem price_bound (I : Input n) (k j : ℕ) (hp : 1 ≤ ρ) :
    ((workUnits I k (amount I ρ j)*priceFactor n j:ℕ):K)+deterministicLimit I k j ρ ≤
      totalLimit I k j ρ := by
  unfold totalLimit deterministicLimit
  rw [mul_add _ (priceFactor n j:K),Nat.cast_mul]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  change (((k+1)*n+(k+1)*slots I ρ j:ℕ):K) ≤ _
  push_cast
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (slot_budget I hp j) (by positivity))

def Complete (I : Input n) (k j : ℕ) (r ρ : K) (g : Memory.CPU.Task (Option (Index n))) :=
  (g.steps:K) ≤ totalLimit I k j ρ ∧
  ∃ q H, g.val = some q ∧ Serves I q H ∧ Spanner I.graph H (2*(k+1)-1) ∧
    (H.card:K) ≤ n*((k:K)+1+(48+24*j)*r*ρ^2)

theorem complete_of_ready (hn : 2 ≤ n) (hp : 1 ≤ ρ)
    {z : Toss I k j (amount I ρ j)}
    (a : Ready I p (amount I ρ j) (Prepared I r ρ j)
      (generate I k j (amount I ρ j) z).val) (u : Requests n) :
    Complete I k j r ρ (machine I k j p (amount I ρ j) z u) := by
  obtain ⟨x,b,e,t,h,c⟩ := a
  obtain ⟨v,w⟩ := machine_ok hn e t c u
  obtain ⟨time,serves,stretch,size⟩ := h u
  refine ⟨?_,_,_,v,serves,stretch,size⟩
  apply (Nat.cast_le.mpr w).trans
  rw [Nat.cast_add]
  exact (add_le_add le_rfl time).trans (price_bound I k j hp)

open Classical in
theorem theorem_6_3 (I : Input n) (hn : 2 ≤ n) (le : k+1 ≤ n)
    (h : 1 ≤ r) (e : r^(k+1) = n) (hp : 1 ≤ ρ) :
    let j := Nat.clog 2 n*100
    let m := amount I ρ j
    let p := threshold (selection h) j
    n^93*(univ.filter fun x : Toss I k j m =>
      ¬∀ u, Complete I k j r ρ (machine I k j p m x u)).card ≤
      Fintype.card (Toss I k j m) := by
  intro j m p
  apply le_trans _ (ready_whp I hn le h e hp)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  obtain ⟨mem,bad⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem,fun a => bad (complete_of_ready hn hp a)⟩

end Spanning.Levels
