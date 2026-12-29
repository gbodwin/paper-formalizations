import LocalError.Unweighted
import LocalError.LightTheorems

noncomputable section
namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} {N : Network V} {H T : Finset (Sym2 V)} {s t : V} {c : ℝ}

abbrev scaled (N : Network V) (hc : 0 < c) : Network V where
  G := N.G
  w e := c * N.w e
  pos e := mul_pos hc (N.pos e)

theorem scale_cost (hc : 0 < c) (p : N.G.Walk s t) :
    (N.scaled hc).cost p = c*N.cost p := by
  induction p with
  | nil => simp
  | cons a p ih => rw [cost_cons,cost_cons,ih,mul_add]

theorem scale_short (hc : 0 < c) (p : N.G.Walk s t) :
    (N.scaled hc).Short p ↔ N.Short p := by
  constructor
  · intro h q
    have hq := h q
    rw [scale_cost,scale_cost] at hq
    exact le_of_mul_le_mul_left hq hc
  · intro h q
    rw [scale_cost,scale_cost]
    exact mul_le_mul_of_nonneg_left (h q) hc.le

theorem scale_weight (hc : 0 < c) (T : Finset (Sym2 V)) :
    (N.scaled hc).weight T = c*N.weight T := by
  unfold weight
  rw [mul_sum]

variable [DecidableEq V]

theorem scale_peak (hc : 0 < c) (p : N.G.Walk s t) :
    (N.scaled hc).peak p = c*N.peak p := by
  unfold peak
  induction p.edges.toFinset using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    rw [fold_insert he,fold_insert he,ih]
    exact (mul_max_of_nonneg _ _ hc.le).symm

theorem scale_spans (hc : 0 < c) {P : Finset (V × V)} {b : ℝ} :
    (N.scaled hc).Spans P H b ↔ N.Spans P H b := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro z hz p hp
    obtain ⟨q,hq,hw⟩ := h.2 z hz p ((scale_short hc p).mpr hp)
    refine ⟨q,hq,?_⟩
    rw [scale_cost,scale_cost,scale_peak] at hw
    apply le_of_mul_le_mul_left _ hc
    linarith
  · intro h
    refine ⟨h.1,?_⟩
    intro z hz p hp
    obtain ⟨q,hq,hw⟩ := h.2 z hz p ((scale_short hc _).mp hp)
    refine ⟨q,hq,?_⟩
    rw [scale_cost,scale_cost,scale_peak]
    linarith [mul_le_mul_of_nonneg_left hw hc.le]

/-- Heavy-edge filtering preserves every chosen shortest path and peak. -/
theorem prune (ht : N.Connected T) (hc : N.weight T < c)
    (p : N.G.Walk s t) (hp : N.Short p) :
    ∀ e ∈ p.edges, N.w e < c := by
  intro e he
  exact ((peak_bound p).2 e he).trans_lt ((peak_le p).trans_lt ((ht.bound p hp).trans_lt hc))

theorem unit_tight (hw : ∀ e ∈ N.G.edgeSet, N.w e = 1)
    {β : ℝ} (hb : β < 1) [Fintype V] (h : N.Spans univ H β) (a : N.G.Adj s t) :
    s(s,t) ∈ H := by
  have hs : N.Short (Walk.cons a .nil) := by
    intro p
    rw [unit_cost hw,unit_cost hw]
    cases p with
    | nil => exact (a.ne rfl).elim
    | cons _ _ => simp
  obtain ⟨p,hp,hc⟩ := h.2 (s,t) (mem_univ _) _ hs
  have h1 := hw _ (N.G.mem_edgeSet.mpr a)
  have he : N.peak (Walk.cons a .nil) = 1 := by simp [peak,h1]
  change N.cost p ≤ N.cost (.cons a .nil) + β*N.peak (.cons a .nil) at hc
  rw [unit_cost hw,cost_cons,h1,cost_nil,he] at hc
  have hlt : p.length < 2 := by exact_mod_cast (show (p.length:ℝ) < 2 by linarith)
  change N.G.Walk s t at p
  cases p with
  | nil => exact (a.ne rfl).elim
  | cons _ q =>
    cases q with
    | nil => exact hp _ (by simp)
    | cons _ _ => simp at hlt
end LocalError.Network
