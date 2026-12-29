import GateOptimization
import Approved16
namespace GraphRegularity.Gate
open Finset Cost GraphRegularity.Dynamic
variable {V : Type} [Fintype V] [DecidableEq V] {r a : ℕ}

theorem budget_mono (w : ℕ) {s t : ℕ} (h : s ≤ t) : budget w s ≤ budget w t := by
  rw [polynomial,polynomial]
  gcongr

/-- Supplied rational graph and weights, a balanced tree, and the exact
score table of the computed candidate pool. Only the last scan is timed. -/
theorem supplied (e : Fin (Fintype.card V) ≃ V)
    (B : V × V → ℚ) (hb : ∀ p, Bits a (B p:ℝ)) {A : Mat V} (ha : ∀ p, (B p:ℝ) = A p)
    (w : V → ℚ) {d : V → ℝ} (hw : ∀ i, (w i:ℝ) = d i) (hd : ∀ i, 0 < d i)
    (t : Dynamic.Tree V) (hv : Valid t) (hu : nodes t = univ)
    (hh : height t ≤ Nat.clog 2 (Fintype.card V))
    (C : Fin r → Cut V) (c : Fin r → ℝ) (H : Mat V) {ε K m : ℝ}
    (hε : 0 < ε) (hk : 0 ≤ K) (hm : 0 ≤ m)
    (he : ∀ p, H p = ∑ i, if inside (C i) p then c i else 0)
    (hc : ∀ i, |c i| * (part d C univ (i,true) * part d C univ (i,false)) ≤ K * m)
    (herr : ∀ S, |rect (A - full d H) S| ≤ ε*m/4)
    (ok : ℕ → Bool) (b : Bool) :
    let n := Fintype.card V
    let D := grid r n K ε
    let L := (TableRun.build w C D t).1
    let M := L ++ [∅]
    let u := WT.fuel n a
    let data := table u (M.map (points B b))
    let f := 2 + ⌈4*(r:ℝ)*K/ε⌉₊
    budget u L.length ≤ budget u ((n+1)*((f*(2*r))^(2*r)*(2*(n+1)))) ∧
    ∃ j, ∃ hj : j < M.length,
      (Trace.advance tick)^[budget u L.length]
        (.load data (L.map (accepts ok)) [] 0 0 (ok 0)) = .out data j (ok M[j].card) ∧
      ∀ S : Finset V, ok S.card → ok M[j].card ∧
        signed b (Dynamic.score A S) ≤ signed b (Dynamic.score A M[j]) + ε*m := by
  intro n D L M u data f
  have g := gridBound (K := K) (δ := ε/2) n r
  rw [show 2 * (ε/2) = ε by ring] at g
  refine ⟨budget_mono u ((TableRun.size w C D t).trans (Nat.mul_le_mul_left _ g)),?_⟩
  obtain ⟨j,hj,eq,trace⟩ := scanTime (points B b) (accepts ok) ∅ u L (fitsScore e B b hb)
  refine ⟨j,hj,?_,?_⟩
  · rw [← eq] at trace
    exact trace
  rw [agrees] at eq
  have same : M[j] = (TableRun.solve B ok b w C D t).1 := eq
  rw [same]
  have p : 4 * (r:ℝ) * Nat.clog 2 n * K ≤ D * ε := by
    apply (div_le_iff₀ hε).mp
    exact (Nat.le_ceil _).trans (by unfold D Dynamic.grid; push_cast; linarith)
  have q : 4 * (r:ℝ) * height t * K ≤ D * ε :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show (height t:ℝ) ≤ Nat.clog 2 n by exact_mod_cast hh) (by positivity)) hk).trans p
  have prec : 2 * r * (height t:ℝ) * (K*m) ≤ D * (ε*m/2) := by
    linarith only [mul_le_mul_of_nonneg_right q hm]
  intro S hs
  have z := TableRun.optimize B ok b ha w hw hd t hv hu C c H he
    (show 0 < D by unfold D Dynamic.grid; omega) prec hc herr S hs
  rwa [show 2 * (ε*m/4) + ε*m/2 = ε*m by ring] at z
end GraphRegularity.Gate
