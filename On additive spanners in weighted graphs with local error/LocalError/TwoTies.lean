import LocalError.RatBudget
namespace LocalError.TwoDP
open SimpleGraph Ordered Network DP Finset
variable {V : Type} [DecidableEq V] [Fintype V] {N : Network V} [DecidableRel N.G.Adj]
  {w : Sym2 V → ℚ} {vs : List V} {s t : V}

def Hop (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ) (s t : V) :=
  fetch (s,0) (table G vs w univ t 0).rows

theorem agree_peak (hv : ∀ v, v ∈ vs) (hw : ∀ e, (w e : ℝ) = N.w e) (s t : V) :
    (Pairwise.route N.G vs w s t).map (Pairwise.key w) =
      (optimum vs w (Ordered.top w : N.G.Walk s t → ℚ)).map (Pairwise.key w) := by
  cases he : optimum vs w (Ordered.top w : N.G.Walk s t → ℚ) with
  | none =>
    cases hr : Pairwise.route N.G vs w s t with
    | none => rfl
    | some p => exact (disconnected hv he p).elim
  | some p =>
    obtain ⟨hs,_⟩ := optimal hv hw he
    obtain ⟨r,hr,hle⟩ := Pairwise.route_bound (w := w) hv p hs
    have hh := (Pairwise.route_spec hv hw hr).1
    have hle' : Pairwise.key w p ≤ Pairwise.key w r :=
      (first_min _ _ he).1 r (candidates hv r hh)
    rw [hr,Option.map_some,Option.map_some,le_antisymm hle hle']

theorem agree_hop (hv : ∀ v, v ∈ vs) (hw : ∀ e, (w e : ℝ) = N.w e) (s t : V) :
    (Hop N.G vs w s t).map (DP.score w) =
      (optimum vs w (Walk.length : N.G.Walk s t → ℕ)).map (DP.score w) := by
  cases he : optimum vs w (Walk.length : N.G.Walk s t → ℕ) with
  | none =>
    cases hr : Hop N.G vs w s t with
    | none => rfl
    | some p => exact (disconnected hv he p).elim
  | some p =>
    obtain ⟨hs,_⟩ := optimal hv hw he
    have hb : Best univ w (Fintype.card V-1) 0 (Hop N.G vs w s t) := sweep_best hv le_rfl
    have hlen := hs.edgeBound
    rw [Walk.length_edges] at hlen
    obtain ⟨r,hr,hle⟩ := hb.2 p ⟨by omega,by simp [missing]⟩
    have hle' : DP.score w p ≤ DP.score w r :=
      (first_min _ _ he).1 r (walks_complete _ _ hv _ r (hb.1 r hr).1)
    rw [hr,Option.map_some,Option.map_some,le_antisymm hle hle']

end LocalError.TwoDP
