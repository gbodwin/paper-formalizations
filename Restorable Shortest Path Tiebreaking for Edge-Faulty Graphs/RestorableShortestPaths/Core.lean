import RestorableShortestPaths.CoreCycles
import RestorableShortestPaths.CoreDigits

/-!
# Theorems 2 and 20

We construct exact integral weights. The common base is 3^m where m is
the number of entries in a covering list of edges. Dividing every weight
by this same positive number gives unit hop weight plus an antisymmetric
rational perturbation. All minimizations in this module are carried out
directly in the integral units. No random-isolation assumptions are needed.
-/

namespace RestorableShortestPaths

universe u

variable {V : Type u} {G : Graph V} {s t : V} {p q E : Route V} {e : Arc V}
  {wgt : Arc V → Int}

def Positive (G : Graph V) (wgt : Arc V → Int) : Prop :=
  ∀ {x y}, G.adj x y → 0 < wgt (x,y)

def RefinesHops (G : Graph V) (wgt : Arc V → Int) : Prop :=
  ∀ {s t p q}, Walk G s t p → Walk G s t q → Simple t p → Simple t q →
    p.length < q.length → cost wgt p < cost wgt q

def SeparatesTies (G : Graph V) (wgt : Arc V → Int) : Prop :=
  ∀ {s t p q}, Walk G s t p → Walk G s t q → Simple t p → Simple t q →
    p.length = q.length → cost wgt p = cost wgt q → p = q

theorem Positive.nonneg (h : Positive G wgt) (hw : Walk G s t p) : 0 ≤ cost wgt p := by
  induction hw with
  | nil => exact Int.le_refl _
  | cons hadj _ ih =>
    rw [cost_cons]
    have := h hadj
    omega

theorem Positive.cycles (h : Positive G wgt) : PositiveCycles G wgt := by
  intro x y p hadj hw _
  have := h.nonneg hw
  have := h hadj
  omega

/-- Minimize on simple walks using a natural-valued measure, show this is
also a minimum in hops, then compare against arbitrary walks by erasure. -/
theorem exists_opt (hpos : Positive G wgt) (href : RefinesHops G wgt)
    (hsep : SeparatesTies G wgt) (hr : Reach G s t) : ∃ p, Opt G wgt s t p := by
  obtain ⟨a,ha⟩ := hr.shortest
  obtain ⟨p,⟨hw,hs⟩,hmin⟩ := exists_minimum (P := fun p => Walk G s t p ∧ Simple t p)
    (fun p => (cost wgt p).toNat) ⟨a,ha.walk,ha.simple⟩
  have hm : ∀ q, Walk G s t q → Simple t q → cost wgt p ≤ cost wgt q := by
    intro q hq hsq
    have hh := hmin q ⟨hq,hsq⟩
    have := hpos.nonneg hq
    omega
  have hshort : Shortest G s t p := by
    refine ⟨hw,fun q hq => Nat.le_trans ?_ (ha.min q hq)⟩
    exact Nat.le_of_not_lt (fun hl => Int.not_lt_of_ge (hm a ha.walk ha.simple)
      (href ha.walk hw ha.simple hs hl))
  refine ⟨p,SimpleOpt.toOpt ⟨hshort,hm,?_⟩ hpos.cycles⟩
  intro q hq hsq hle
  have hlen := hshort.min _ hq
  have hc := hm _ hq hsq
  have hn : ¬ p.length < q.length := fun hl => Int.not_lt_of_ge hle (href hw hq hs hsq hl)
  exact hsep hq hw hsq hs (by omega) (by omega)

namespace Ternary

variable [DecidableEq V]

theorem cost_eq (E p : Route V) :
    cost (perturbed (scale E) (delta E)) p = scale E * p.length + bias E p := by
  unfold bias
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [cost_cons, cost_cons, ih, perturbed, List.length_cons, Int.natCast_add_one,
      Int.mul_add, Int.mul_one]
    omega

theorem refines (G : Graph V) (E : Route V) :
    RefinesHops G (perturbed (scale E) (delta E)) := by
  intro s t p q _ _ hp hq hl
  have hp' := bias_bound E (bounded hp.nodup)
  have hq' := bias_bound E (bounded hq.nodup)
  have hmul := Int.mul_le_mul_of_nonneg_left (a := (p.length : Int) + 1)
    (b := q.length) (by omega) (Int.le_of_lt (scale_pos E))
  rw [Int.mul_add,Int.mul_one] at hmul
  rw [cost_eq,cost_eq]
  omega

theorem separates (hE : Covers G E) :
    SeparatesTies G (perturbed (scale E) (delta E)) := by
  intro s t p q hw hw' hp hq hl hc
  rw [cost_eq,cost_eq,hl] at hc
  exact injective hE hp hq hw hw' (by omega)

theorem optimum (hE : Covers G E) (hr : Reach G s t) :
    ∃ p, Opt G (perturbed (scale E) (delta E)) s t p :=
  exists_opt (fun _ => positive _ _) (refines G E) (separates hE) hr

/-- A single weight assignment suffices simultaneously for every fault
budget and every surviving graph. -/
theorem atw (hE : Covers G E) (f : Nat) : ATW G f (scale E) (delta E) :=
  ⟨anti G E,fun F _ _ _ _ hr => optimum (hE.without F) hr⟩

end Ternary

/-- Finite edge cover, allowing even an infinite collection of isolated vertices. -/
def FiniteEdges (G : Graph V) : Prop := ∃ E, Covers G E

/-- Finiteness of the vertex type in the enumeration form. -/
def FiniteVertices (V : Type u) : Prop := ∃ vs : List V, ∀ v, v ∈ vs

theorem FiniteVertices.edges (h : FiniteVertices V) (G : Graph V) : FiniteEdges G := by
  obtain ⟨vs,hvs⟩ := h
  refine ⟨vs.flatMap (fun u => vs.map (fun v => (u,v))),?_⟩
  intro s t _
  exact ⟨(s,t),List.mem_flatMap.mpr ⟨s,hvs _,List.mem_map.mpr ⟨t,hvs _,rfl⟩⟩,Or.inl rfl⟩

theorem finiteFin (n : Nat) : FiniteVertices (Fin n) :=
  ⟨List.finRange n,List.mem_finRange⟩

/-- Theorem 20 in exact scaled units. The base, perturbation, positivity
and all fault budgets are included in the conclusion. -/
theorem theorem20_edges (G : Graph V) (h : FiniteEdges G) :
    ∃ (base : Int) (δ : Arc V → Int), 0 < base ∧ Positive G (perturbed base δ) ∧
      ∀ f, ATW G f base δ := by
  classical
  obtain ⟨E,hE⟩ := h
  exact ⟨Ternary.scale E,Ternary.delta E,Ternary.scale_pos E,
    fun _ => Ternary.positive _ _,Ternary.atw hE⟩

theorem theorem20 (G : Graph V) (h : FiniteVertices V) :
    ∃ (base : Int) (δ : Arc V → Int), 0 < base ∧ Positive G (perturbed base δ) ∧
      ∀ f, ATW G f base δ :=
  theorem20_edges G (h.edges G)

/-- The family used in applications. Its zero-fault choices are fixed
before any fault is presented. -/
theorem exists_family (G : Graph V) (h : FiniteEdges G) (f : Nat) :
    ∃ ρ, RPTS G f ρ ∧ Stable G f ρ ∧ FamilyConsistent G f ρ ∧ Restorable G f ρ := by
  obtain ⟨_,_,_,_,hall⟩ := theorem20_edges G h
  obtain ⟨ρ,hρ⟩ := (hall f).generate
  exact ⟨ρ,theorem19 (hall f) hρ⟩

theorem theorem2_edges (G : Graph V) (h : FiniteEdges G) :
    ∃ π, Tiebreaking G π ∧ Consistent G π ∧
      ∀ e : Arc V, G.adj e.1 e.2 → ∀ s t, Reach (G.delete e) s t → Restores G π e s t := by
  obtain ⟨ρ,hr,_,hc,ha⟩ := exists_family G h 1
  have hv : Valid G [] := by simp [Valid]
  exact ⟨ρ [],hr [] hv (by simp),hc [] hv (by simp),ha [] hv (by simp)⟩

/-- Theorem 2, v4 p. 2. One choice function on ordered pairs, independent of
the failing edge. The second preselected path runs from t to x and must be
reversed. The resulting shortest walk is simple by `Shortest.simple`. -/
theorem theorem2 (G : Graph V) (h : FiniteVertices V) :
    ∃ π, Tiebreaking G π ∧ Consistent G π ∧
      ∀ e : Arc V, G.adj e.1 e.2 → ∀ s t, Reach (G.delete e) s t →
        ∃ x, Reach G s x ∧ Reach G t x ∧
          Shortest (G.delete e) s t (π s x ++ rev (π t x)) :=
  theorem2_edges G (h.edges G)

end RestorableShortestPaths
