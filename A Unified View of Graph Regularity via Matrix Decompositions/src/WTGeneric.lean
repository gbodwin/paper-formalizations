import WTSolve
open Finset
namespace GraphRegularity.WT
open Machine Cost GraphRegularity.Dynamic Algorithmic
variable {V : Type} [Fintype V] [DecidableEq V] {r a c q : ℕ}

/-- A table may be prepared from any ordered masks meeting the mathematical
certificate. No hypothesis about how the initial sequence is generated. -/
theorem generic (E : Fin (Fintype.card V) ≃ V) (B : V × V → ℚ) (ok : ℕ → Bool)
    (b : Bool) (w : V → ℚ) (C : Fin r → Cut V)
    (hb : ∀ p, Bits a (B p:ℝ)) (hw : ∀ i, Bits a (w i:ℝ))
    (hr : 0 < r) (hn : r ≤ Fintype.card V) (hc : r ≤ c*q^2)
    (t : Dynamic.Tree V) (ht : Valid t) (hu : nodes t = univ)
    (hh : height t ≤ Nat.clog 2 (Fintype.card V))
    {A : Mat V} (ha : ∀ p, (B p:ℝ) = A p) {e : V → ℝ} (he : ∀ i, (w i:ℝ) = e i)
    (hp : ∀ i, 0 < e i) (z : Fin r → ℝ) (H : Mat V) {τ err : ℝ}
    (hex : ∀ p, H p = ∑ i, if inside (C i) p then z i else 0)
    (htol : 0 < τ)
    (hbnd : ∀ i, |z i| * (Dynamic.part e C univ (i,true) * Dynamic.part e C univ (i,false)) ≤ τ)
    (herr : ∀ S, |rect (A - full e H) S| ≤ err) :
    let d := resolution r (height t)
    let u := run E B ok b w C a d t
    let T := decode E u.1
    T = (TableRun.solve B ok b w C d t).1 ∧
    (buildRows E w C d (width (Fintype.card V) a) t).1.2.length ≤
      2^(Fast.exponent c q)*(2*(Fintype.card V+1)^2) ∧
    u.2 ≤ limit (Fintype.card V) a c q ∧
    ∀ S : Finset V, ok S.card → ok T.card ∧
      signed b (Dynamic.score A S) ≤ signed b (Dynamic.score A T) + (2*err+τ) := by
  intro d u T
  obtain ⟨eq,cost⟩ := solved B ok b w C E hb hw hr hn hc t ht hu hh
  have same : T = (TableRun.solve B ok b w C d t).1 := by
    unfold T u
    rw [eq,decode_encode]
  refine ⟨same,?_,cost,?_⟩
  · rw [rows_eq E w C d (a := width (Fintype.card V) a) (fun i => (hw i).mono (Nat.le_add_right _ _)) (width_ok a hn hh)]
    dsimp only
    rw [List.length_map]
    exact TableRun.length_bound w C hr hc hh t
  rw [same]
  have prec : 2 * r * (height t:ℝ) * τ ≤ d * τ := by
    unfold d resolution
    push_cast
    linarith only [htol]
  exact TableRun.optimize B ok b ha w he hp t ht hu C z H hex
    (by unfold d resolution; omega : 0 < d) prec hbnd herr

end GraphRegularity.WT
