import GreedyShortcuts.ChainCoverResidualWitness

/-! A strictly improving residual witness contains a negative simple
directed cycle. Work with the actual returned walk and extract its first
cycle by decomposing a suffix. -/
namespace GreedyShortcuts.FlowPriceTransport.Sweep

open DirectedPaths SimpleGraph ChainCoverFlow FiniteDifferenceConstraints
open LinearDistancePreservers.ConsistentTiebreaking

variable {n : ℕ}

private structure ClosedSegment {s t : Fin n} (p : DWalk s t) where
  vertex : Fin n
  neighbor : Fin n
  before : DWalk s vertex
  first : (⊤ : SimpleGraph (Fin n)).Adj vertex neighbor
  rest : DWalk neighbor vertex
  after : DWalk vertex t
  simpleRest : rest.IsPath
  decomposes : before.append ((Walk.cons first rest).append after) = p

private def ClosedSegment.cycle {s t : Fin n} {p : DWalk s t} (a : ClosedSegment p) :
    DWalk a.vertex a.vertex := .cons a.first a.rest

private def splitClosedSegment {s t : Fin n} (p : DWalk s t) : PSum p.IsPath (ClosedSegment p) :=
  match p with
  | .nil => .inl (by simp)
  | @Walk.cons _ _ x y t ed path =>
    match splitClosedSegment path with
    | .inr segment => .inr {
        vertex := segment.vertex
        neighbor := segment.neighbor
        before := .cons ed segment.before
        first := segment.first
        rest := segment.rest
        after := segment.after
        simpleRest := segment.simpleRest
        decomposes := by
          rw [Walk.cons_append,segment.decomposes]
    }
    | .inl hpath =>
      if hx : x ∈ path.support then
        .inr {
          vertex := x
          neighbor := y
          before := .nil
          first := ed
          rest := path.takeUntil x hx
          after := path.dropUntil x hx
          simpleRest := hpath.takeUntil hx
          decomposes := by rw [Walk.nil_append,Walk.cons_append,path.take_spec hx]
        }
      else .inl ((Walk.cons_isPath_iff ed path).mpr ⟨hpath,hx⟩)

private theorem reverse_allowed {R : Fin n → Fin n → Prop} {s t : Fin n} (p : DWalk s t)
    (hp : Allowed (Function.swap R) p) : Allowed R p.reverse := by
  induction p with
  | nil => exact allowed_nil _ _
  | @cons s u t ed p ih =>
    obtain ⟨he,hp'⟩ := (allowed_cons _ ed p).mp hp
    rw [Walk.reverse_cons]
    exact (allowed_append _ _ _).mpr ⟨ih hp', (allowed_cons _ _ _).mpr ⟨he,allowed_nil _ _⟩⟩

private theorem reverse_weight (cost : Fin n → Fin n → ℤ) {s t : Fin n} (p : DWalk s t) :
    weight cost p.reverse = weight (Function.swap cost) p := by
  induction p with
  | nil => rfl
  | cons ed p ih =>
    simp only [Walk.reverse_cons,weight_append,weight,ih,add_zero,Function.swap,add_comm]

private theorem reverse_traverse {s t : Fin n} (p : DWalk s t) (x y : Fin n) :
    traverse p.reverse x y = traverse p y x := by
  induction p with
  | nil => rfl
  | cons ed p ih =>
    simp [Walk.reverse_cons,traverse_append,ChainCoverFlow.traverse,ih,and_comm,Nat.add_comm]

private theorem ClosedSegment.cycle_negative {R : Fin n → Fin n → Prop}
    (cost : Fin n → Fin n → ℤ) {s t : Fin n} {p : DWalk s t} (segment : ClosedSegment p)
    (hp : Allowed R p) (hshort : ∀ u (q : DWalk s u), Allowed R q → q.length < p.length →
      weight cost p < weight cost q) : Allowed R segment.cycle ∧ weight cost segment.cycle < 0 := by
  have hd : segment.before.append (segment.cycle.append segment.after) = p := segment.decomposes
  obtain ⟨hb,hca⟩ := (allowed_append _ _ _).mp (hd.symm ▸ hp)
  obtain ⟨hc,ha⟩ := (allowed_append _ _ _).mp hca
  refine ⟨hc,?_⟩
  have hlen := congrArg Walk.length hd
  rw [Walk.length_append,Walk.length_append] at hlen
  have hpos : 0 < segment.cycle.length := by simp [ClosedSegment.cycle]
  have hless : (segment.before.append segment.after).length < p.length := by
    rw [Walk.length_append]
    omega
  have hweight := (hshort t _ ((allowed_append _ _ _).mpr ⟨hb,ha⟩) hless)
  rw [weight_append] at hweight
  have hfull := congrArg (weight cost) hd
  rw [weight_append,weight_append] at hfull
  omega

/-- Return feasible prices or one forward-oriented negative cycle. -/
def residualAudit (arcs : List (Arc n)) : Option (Vector ℤ n ⊕ (Σ v : Fin n, DWalk v v)) :=
  match inspectResidual arcs with
  | .inl prices => some (.inl prices)
  | .inr witness =>
    match splitClosedSegment witness.backwards with
    | .inl _ => none
    | .inr segment => some (.inr ⟨segment.vertex,segment.cycle.reverse⟩)

theorem residualAudit_spec (R : Fin n → Fin n → Prop) (cost : Fin n → Fin n → ℤ) (arcs : List (Arc n))
    (hrows : ∀ u v c, (⟨u,v,c⟩ : Arc n) ∈ arcs ↔ R u v ∧ c = cost u v)
    (hloop : ∀ v, ¬ R v v) :
    match residualAudit arcs with
    | none => False
    | some (.inl price) => ∀ u v, R u v → price[v.val] ≤ price[u.val]+cost u v
    | some (.inr ⟨_,cycle⟩) =>
      Allowed R cycle ∧ cycle.length ≤ n ∧ (∀ u v, traverse cycle u v ≤ 1) ∧ weight cost cycle < 0 := by
  have h := inspectResidual_spec R cost arcs hrows hloop
  cases hr : inspectResidual arcs with
  | inl values => simpa only [residualAudit,hr] using h
  | inr witness =>
    simp only [hr] at h
    obtain ⟨hpath,hlen,hcost,hshort⟩ := h
    cases hc : splitClosedSegment witness.backwards with
    | inl hs =>
      have hlen' := hs.length_lt
      rw [Fintype.card_fin,hlen] at hlen'
      exact False.elim (Nat.lt_irrefl _ hlen')
    | inr segment =>
      simp only [residualAudit,hr,hc]
      obtain ⟨ha,hw⟩ := segment.cycle_negative (Function.swap cost) hpath (by
        intro _ q hq hl
        rw [← hcost]
        exact hshort _ q hq (hl.trans_eq hlen))
      refine ⟨reverse_allowed _ ha,?_,fun u v => ?_,?_⟩
      · have hlen' : segment.rest.length < n := by
          simpa only [Fintype.card_fin] using segment.simpleRest.length_lt
        simpa only [Walk.length_reverse,ClosedSegment.cycle,Walk.length_cons] using Nat.succ_le_of_lt hlen'
      · rw [reverse_traverse]
        exact traverse_simple_cycle_le_one segment.first segment.rest segment.simpleRest v u
      · rw [reverse_weight]
        exact hw

end GreedyShortcuts.FlowPriceTransport.Sweep
