import SuppliedChoice
import Schemes
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Dynamic
open Calibrated Ratio
variable {V : Type} [Fintype V] [Nonempty V] {r : ℕ}

/-- The author's fixed-input quarter-residual qualification. The same
balanced tree and grid suffice for the three optimization problems. -/
theorem approved16 (A : Mat V) {d : V → ℝ} (hd : ∀ i, 0 < d i)
    (C : Fin r → Cut V) (c : Fin r → ℝ) (H : Mat V) {ε K mass : ℝ}
    (hε : 0 < ε) (hk : 0 ≤ K) (hm : 0 ≤ mass)
    (he : ∀ p, H p = ∑ i, if inside (C i) p then c i else 0)
    (hc : ∀ i, |c i| * (part d C univ (i,true) * part d C univ (i,false)) ≤ K * mass)
    (ha : ∀ S, |rect (A - full d H) S| ≤ ε*mass/4) :
    let n := Fintype.card V
    let D := grid r n K ε
    let a := 2 + ⌈4*(r:ℝ)*K/ε⌉₊
    ∃ t : Tree V, Valid t ∧ nodes t = univ ∧ height t ≤ Nat.clog 2 n ∧
    (∀ u : Tree V, (candidates D u d C).card ≤ (n+1) * ((a*(2*r))^(2*r) * (2*(n+1)))) ∧
    let f := bestSide A (candidates D t d C)
    Ratio.additive A (ε*mass) f free true ∧
    Ratio.additive A (ε*mass) f (bis V) true ∧ Ratio.additive A (ε*mass) f (bis V) false := by
  intro n D a
  obtain ⟨t,hv,hu,hh,sz,w⟩ := supplied_target A hd C c H hε hk hm he hc ha
  have g := gridBound (K := K) (δ := ε/2) n r
  rw [show 2 * (ε/2) = ε by ring] at g
  refine ⟨t,hv,hu,hh,fun u => (sz u).trans (Nat.mul_le_mul_left _ g),?_⟩
  let f := bestSide A (candidates D t d C)
  have solve (ok : ℕ → Prop) (b : Bool) (S : Finset V) (hs : ok S.card) :
      Ratio.additive A (ε*mass) f ok b :=
    ⟨(w ok b S hs).1,fun T ht => (w ok b T ht).2⟩
  obtain ⟨S,_,hS⟩ := exists_subset_card_eq
    (show Fintype.card V / 2 ≤ (univ : Finset V).card by rw [card_univ]; omega)
  exact ⟨solve free true ∅ trivial,solve (bis V) true S hS,solve (bis V) false S hS⟩

end GraphRegularity.Dynamic
