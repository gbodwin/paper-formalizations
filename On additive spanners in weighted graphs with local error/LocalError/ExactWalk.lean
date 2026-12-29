import LocalError.Ordered
import LocalError.RunDeletion
namespace LocalError.Ordered
open SimpleGraph Finset Network
variable {V B : Type} [DecidableEq V] {G : SimpleGraph V}
  {N : Network V} {s t : V} {w : Sym2 V → ℚ}

def price (w : Sym2 V → ℚ) (p : G.Walk s t) := (p.edges.map w).sum
def top (w : Sym2 V → ℚ) (p : G.Walk s t) := p.edges.toFinset.fold max 0 w

omit [DecidableEq V] in
theorem price_cast (hw : ∀ e, (w e : ℝ) = N.w e) (p : N.G.Walk s t) :
    (price w p : ℝ) = N.cost p := by
  induction p with
  | nil => simp [price]
  | cons a p ih =>
    unfold price at *
    simp [hw,ih]

theorem top_cast (hw : ∀ e, (w e : ℝ) = N.w e) (p : N.G.Walk s t) :
    (top w p : ℝ) = N.peak p := by
  unfold top peak
  induction p.edges.toFinset using Finset.induction_on with
  | empty => simp
  | @insert e r he ih => rw [fold_insert he,fold_insert he];simp [ih,hw]

variable [Fintype V] [LinearOrder B]
def optimum [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (rank : G.Walk s t → B) :=
  chooseMin (fun p => toLex (price w p,rank p)) (walks G vs (Fintype.card V - 1) s t)

variable [DecidableRel N.G.Adj] {vs : List V} {rank : N.G.Walk s t → B}

theorem candidates (hv : ∀ v, v ∈ vs) (p : N.G.Walk s t) (hp : N.Short p) :
    p ∈ walks N.G vs (Fintype.card V - 1) s t := by
  apply walks_complete _ _ hv
  have h := hp.edgeBound
  rw [Walk.length_edges] at h
  omega

theorem disconnected (hv : ∀ v, v ∈ vs) (h : optimum vs w rank = none)
    (p : N.G.Walk s t) : False := by
  obtain ⟨q,hq⟩ := short_exists p
  have hm := candidates hv q hq
  rw [(empty_iff ..).mp h] at hm
  contradiction

theorem optimal (hv : ∀ v, v ∈ vs) (hw : ∀ e, (w e : ℝ) = N.w e)
    {p : N.G.Walk s t} (h : optimum vs w rank = some p) :
    N.Short p ∧ ∀ q : N.G.Walk s t, N.Short q → rank p ≤ rank q := by
  have hs (q : N.G.Walk s t) (hq : N.Short q) :
      N.cost p < N.cost q ∨ N.cost p = N.cost q ∧ rank p ≤ rank q := by
    have he := Prod.Lex.le_iff.mp ((first_min _ _ h).1 _ (candidates hv q hq))
    change price w p < price w q ∨ price w p = price w q ∧ rank p ≤ rank q at he
    rw [← price_cast hw p,← price_cast hw q]
    simpa using he
  constructor
  · intro q
    obtain ⟨r,hr⟩ := short_exists q
    exact (or_iff_not_imp_left.mp (hs r hr) (not_lt_of_ge (hr p))).1.le.trans (hr q)
  intro q hq
  exact ((hs q hq).resolve_left (not_lt_of_ge (hq p))).2
end LocalError.Ordered
