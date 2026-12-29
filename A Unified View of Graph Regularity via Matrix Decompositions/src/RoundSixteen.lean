import RoundClosed
import GateSupplied
namespace GraphRegularity.Gate.Run
open Finset GraphRegularity.Dynamic
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}

/-- Theorem 16 from encoded candidate masks. Construction of the tree
and the retained candidate pool precede the first state timed here. -/
theorem sixteen (l : List V) (hn : l.Nodup) (hu : l.toFinset = univ)
    (g : V → V → Bool) {A : Mat V} (ha : ∀ p, (graphQ g p:ℝ) = A p)
    (w : V → ℚ) {d : V → ℝ} (hw : ∀ i, (w i:ℝ) = d i) (hd : ∀ i, 0 < d i)
    (t : Dynamic.Tree V) (hv : Valid t) (ht : nodes t = univ)
    (hh : height t ≤ Nat.clog 2 (Fintype.card V))
    (C : Fin r → Cut V) (c : Fin r → ℝ) (H : Mat V) {ε K mass : ℝ}
    (hε : 0 < ε) (hk : 0 ≤ K) (hm : 0 ≤ mass)
    (he : ∀ p, H p = ∑ i, if inside (C i) p then c i else 0)
    (hc : ∀ i, |c i| * (part d C univ (i,true) * part d C univ (i,false)) ≤ K * mass)
    (herr : ∀ S, |rect (A - full d H) S| ≤ ε*mass/4) (m b : Bool) :
    let n := Fintype.card V
    let D := grid r n K ε
    let L := (TableRun.build w C D t).1
    let ok := halves m n
    let graph := Edges.matrix g l l
    let f := 2 + ⌈4*(r:ℝ)*K/ε⌉₊
    duration n L.length ≤ duration n ((n+1)*((f*(2*r))^(2*r)*(2*(n+1)))) ∧
    ∃ T : Finset V,
      (Trace.advance (step m b))^[duration n L.length]
        (beginRun n (Pool.input l L) graph) = .done graph (ok T.card) (mask l T) ∧
      ∀ S : Finset V, ok S.card → ok T.card ∧
        signed b (Dynamic.score A S) ≤ signed b (Dynamic.score A T) + ε*mass := by
  intro n D L ok graph f
  have len : l.length = n := by rw [← List.toFinset_card_of_nodup hn,hu,card_univ]
  have clock := complete l hn hu g m b L
  dsimp only at clock
  rw [len] at clock
  have cap := gridBound (K := K) (δ := ε/2) n r
  rw [show 2 * (ε/2) = ε by ring] at cap
  refine ⟨durationMono n ((TableRun.size w C D t).trans (Nat.mul_le_mul_left _ cap)),_,clock,?_⟩
  have hb (p : V × V) : Cost.Bits 0 (graphQ g p:ℝ) := by
    unfold graphQ
    split
    · rw [Rat.cast_one]; exact Cost.Bits.one
    · rw [Rat.cast_zero]; exact Cost.Bits.zero
  let e := (Fintype.equivFin V).symm
  obtain ⟨_,j,hj,u,a⟩ := supplied e _ hb ha w hw hd t hv ht hh C c H hε hk hm he hc herr ok b
  obtain ⟨k,hk',eq,z⟩ := scanTime (points (graphQ g) b) (accepts ok) ∅ (WT.fuel n 0) L
    (fitsScore e _ b hb)
  change (Trace.advance tick)^[budget (WT.fuel n 0) L.length]
    (.load _ (L.map (accepts ok)) [] 0 0 (ok 0)) = _ at u
  have jk : j = k := (Scan.out.inj (u.symm.trans z)).2.1
  subst j
  rw [agrees] at eq
  rw [eq] at a
  exact a
end GraphRegularity.Gate.Run
