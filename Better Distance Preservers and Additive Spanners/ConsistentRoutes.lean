import UniqueRoutes
namespace Better.Ties
open Finset Balls
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {B : ℕ}

theorem canonical_rule (G : SimpleGraph V) (big : 2*2^Fintype.card V ≤ B) :
    ∃ rule : V → V → ℕ → V, ∀ {x y n} (w : Walk (arcs G) x y n), Best B w → Canonical rule w := by
  classical
  have ex (x y : V) : ∃ f : ℕ → V, ∀ {n} (w : Walk (arcs G) x y n), Best B w →
      ∀ i ≤ n, w.atV i = f i := by
    by_cases r : G.Reachable x y
    · obtain ⟨_,u,_,h⟩ := choose_best big r
      exact ⟨u.atV,fun {_} _ p => (p.unique h big).2⟩
    refine ⟨fun _ => x,?_⟩
    intro n w
    exact (r (SimpleGraph.reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top n)
      (walk_bound (H := G) (fun _ _ h => mem_arcs.mp h) w)))).elim
  choose rule spec using ex
  have sy : Symm (arcs G) := fun _ _ e => mem_arcs.mpr (mem_arcs.mp e).symm
  refine ⟨rule,?_⟩
  intro x y n w h i k j ik kj jn
  have part := h.part (ik.le.trans kj.le) jn
  have l := spec _ _ _ part (k-i) (by omega)
  have r := spec _ _ _ (part.rev sy) (j-k) (by omega)
  simp only [Walk.rev,Walk.portion,show j-i-(j-k)=k-i by omega,Nat.add_sub_of_le ik.le] at l r
  exact ⟨l,r⟩

/-- A common subpath rule for all reachable pairs, without a connectivity hypothesis. -/
theorem component_schemes (G : SimpleGraph V) (big : 2*2^Fintype.card V ≤ B) :
    ∃ (rule : V → V → ℕ → V)
      (π : (p : V × V) → G.Reachable p.1 p.2 → Route (arcs G) (arcs G) p),
      ∀ p r, Best B (π p r).w ∧ Canonical rule (π p r).w := by
  obtain ⟨f,hf⟩ := canonical_rule G big
  have ex (p : V × V) (r : G.Reachable p.1 p.2) :
      ∃ u : Route (arcs G) (arcs G) p, Best B u.w := by
    obtain ⟨n,w,h,k⟩ := choose_best big r
    exact ⟨⟨n,w,h⟩,k⟩
  choose π spec using ex
  exact ⟨f,π,fun p r => ⟨spec p r,hf _ (spec p r)⟩⟩

/-- Section 2.1, deterministic perturbation. The arbitrary base B may be
taken arbitrarily large, leaving positive symmetric edge increments. -/
theorem consistent_scheme (G : SimpleGraph V) (connected : ∀ x y, G.Reachable x y)
    (big : 2*2^Fintype.card V ≤ B) :
    ∃ π : Scheme G, Consistent π ∧ (∀ p, Best B (π p).w) ∧
      ∀ p n (v : Walk (arcs G) p.1 p.2 n), Best B v →
        (π p).n = n ∧ ∀ i ≤ n, (π p).w.atV i = v.atV i := by
  obtain ⟨f,π,h⟩ := component_schemes G big
  let r : Scheme G := fun p => π p (connected _ _)
  have opt : ∀ p, Best B (r p).w := fun p => (h p _).1
  refine ⟨r,consistent_of_rule r f (fun p => (h p _).2),opt,?_⟩
  intro p n v hv
  obtain ⟨eq,same⟩ := (opt p).unique hv big
  exact ⟨eq,fun i hi => same i (hi.trans eq.ge)⟩

theorem small_increment (x y : V) (h : 2*2^Fintype.card V ≤ B) :
    0 < mark x + mark y ∧ mark x + mark y < B := by
  have bound (u : V) : mark u < 2^Fintype.card V :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) (Fintype.equivFin V u).isLt
  exact ⟨by unfold mark;positivity,by have := bound x;have := bound y;omega⟩
end Better.Ties
