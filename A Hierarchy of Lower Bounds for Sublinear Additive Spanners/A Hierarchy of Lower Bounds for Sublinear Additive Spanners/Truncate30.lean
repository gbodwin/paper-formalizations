import Assemble30
import Own44
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.Upper.Promote
open scoped Classical
noncomputable section
namespace Preliminary
variable {V : Type} {G S : Graph V} {E D : Edges V}
  {A B : Set V} {x y : V} {K R L ℓ C I n : ℕ}

open Finset
variable [Fintype V]
def chances (n K R : ℕ) := rate30 n R (term n K R)

theorem expectation30 (G : Graph V) (hn : 0 < Fintype.card V) (K : ℕ) (hr : 0<R) :
    chain (chances (Fintype.card V) K R) K (fun s =>
      (((K+1)*Fintype.card V+∑ i ∈ range (K+1), charge30 G K R i s : ℕ):ℝ)) ≤
      (K+1:ℝ)*Fintype.card V + (K+1:ℝ)*term (Fintype.card V) K R := by
  let n := Fintype.card V
  let Z := term n K R
  let p := chances n K R
  have hz : 0 < Z := by unfold Z n term; positivity
  have per (i : ℕ) (hi : i ≤ K) :
      chain p K (fun s => (charge30 G K R i s:ℝ)) ≤ Z := by
    rcases hi.eq_or_lt with rfl|l
    · exact Preliminary.last G hn hz hr (balanced hn hr _)
    exact Preliminary.before_last G hn hz hr l
  have tot : (∑ i ∈ range (K+1), chain p K (fun s => (charge30 G K R i s:ℝ))) ≤
      ((K:ℝ)+1)*Z := by
    simpa only [card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using
      sum_le_card_nsmul (range (K+1)) (fun i => chain p K (fun s => (charge30 G K R i s:ℝ)))
        Z (fun i hi => per i (by simpa using hi))
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_sum]
  rw [linear p K (fun _ => ((K:ℝ)+1)*n)
      (fun s => ∑ i ∈ range (K+1), (charge30 G K R i s:ℝ)),constant,
    sum_chain p K (K+1) (fun i s => (charge30 G K R i s:ℝ))]
  exact add_le_add le_rfl tot

theorem stz30 (G : Graph V) (hn : 0<Fintype.card V) (hk : 2≤K) (R : ℕ) :
    ∃ D : History V → Edges V,
      (∀ s x y d, Walk G.adj x y d → 5^K ≤ d → d ≤ R^K →
        ∃ e, Near (subgraph G (D s)) x y (d+e) ∧ (e:ℝ)≤50*K*(d:ℝ)^power K) ∧
      chain (chances (Fintype.card V) K (R+2)) K
        (fun s => ((subgraph G (D s)).simple.edgeFinset.card:ℝ)) ≤
        (K+1:ℝ)*Fintype.card V+(K+1:ℝ)*term (Fintype.card V) K (R+2) := by
  choose D c j using assemble30 G K R
  refine ⟨D,fun s _ _ _ => (j s).some.stretch hk,?_⟩
  have g : 0<R+2 := by omega
  apply le_trans _ (expectation30 G hn K g)
  apply Promote.compare _ (Preliminary.rate_ok hn (by unfold term;positivity) g)
  exact fun s => Nat.cast_le.mpr ((Upper.edges _ _).trans (c s))

end Preliminary
end
