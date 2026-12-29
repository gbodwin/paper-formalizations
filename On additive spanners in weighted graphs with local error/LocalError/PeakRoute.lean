import LocalError.PeakSweep
namespace LocalError.Pairwise
open SimpleGraph Finset Network Ordered DP
variable {V : Type} [DecidableEq V] [Fintype V] {N : Network V} {s t : V}
  {w : Sym2 V → ℚ} {vs : List V}

def route (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (s t : V) := fetch (s,0) (peakSweep G vs w univ t 0 (Fintype.card V - 1)).rows

variable [DecidableRel N.G.Adj]

theorem route_bound (hv : ∀ v, v ∈ vs) (p : N.G.Walk s t) (hp : N.Short p) :
    ∃ r, route N.G vs w s t = some r ∧ key w r ≤ key w p := by
  have hl := hp.edgeBound
  rw [Walk.length_edges] at hl
  apply (peakSweep_best hv le_rfl).2
  exact ⟨by omega,by simp [missing]⟩

theorem absent (hv : ∀ v, v ∈ vs) (h : route N.G vs w s t = none)
    (p : N.G.Walk s t) : False := by
  obtain ⟨q,hq⟩ := short_exists p
  obtain ⟨r,hr,_⟩ := route_bound (w := w) hv q hq
  rw [h] at hr
  contradiction

theorem route_spec (hv : ∀ v, v ∈ vs) (hw : ∀ e, (w e : ℝ) = N.w e)
    {p : N.G.Walk s t} (h : route N.G vs w s t = some p) :
    N.Short p ∧ ∀ q : N.G.Walk s t, N.Short q → N.peak p ≤ N.peak q := by
  have hs (q : N.G.Walk s t) (hq : N.Short q) :
      N.cost p < N.cost q ∨ N.cost p = N.cost q ∧ N.peak p ≤ N.peak q := by
    obtain ⟨r,hr,hm⟩ := route_bound (w := w) hv q hq
    obtain rfl := Option.some.inj (hr.symm.trans h)
    rw [← price_cast hw,← price_cast hw,← top_cast hw,← top_cast hw]
    simpa [key] using Prod.Lex.le_iff.mp hm
  constructor
  · intro q
    obtain ⟨r,hr⟩ := short_exists q
    exact (or_iff_not_imp_left.mp (hs r hr) (not_lt_of_ge (hr p))).1.le.trans (hr q)
  intro q hq
  exact ((hs q hq).resolve_left (not_lt_of_ge (hq p))).2
end LocalError.Pairwise
