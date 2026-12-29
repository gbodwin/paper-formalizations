import RandomOptimal
namespace Better.Noise
open Finset Balls MeasureTheory
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V} {n : ℕ}
    {δ : ℝ} {U g : Sym2 V → ℝ}

theorem Optimal.rev {w : Walk (arcs G) x y n} (h : Optimal g w) (sy : Symm (arcs G)) :
    Optimal g (w.rev sy) := by
  intro m v
  have e := h (v.rev sy)
  rwa [energy_rev] at e ⊢

theorem Optimal.part {w : Walk (arcs G) x y n} (h : Optimal g w)
    {i j : ℕ} (ij : i ≤ j) (jn : j ≤ n) : Optimal g (w.portion i j ij jn) := by
  intro k v
  have e := h (((w.pre i (ij.trans jn)).join v).join (w.post j jn))
  rw [energy_join,energy_join,energy_split g w ij jn] at e
  exact le_of_add_le_add_left (le_of_add_le_add_right e)

theorem canonical_rule (G : SimpleGraph V) (big : Good δ U) :
    ∃ rule : V → V → ℕ → V, ∀ {x y n} (w : Walk (arcs G) x y n), Optimal (weight δ U) w → Canonical rule w := by
  classical
  have ex (x y : V) : ∃ f : ℕ → V, ∀ {n} (w : Walk (arcs G) x y n), Optimal (weight δ U) w →
      ∀ i ≤ n, w.atV i = f i := by
    by_cases r : G.Reachable x y
    · obtain ⟨_,u,_,h⟩ := optimum big r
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
theorem component_schemes (G : SimpleGraph V) (big : Good δ U) :
    ∃ (rule : V → V → ℕ → V)
      (π : (p : V × V) → G.Reachable p.1 p.2 → Route (arcs G) (arcs G) p),
      ∀ p r, Optimal (weight δ U) (π p r).w ∧ Canonical rule (π p r).w := by
  obtain ⟨f,hf⟩ := canonical_rule G big
  have ex (p : V × V) (r : G.Reachable p.1 p.2) :
      ∃ u : Route (arcs G) (arcs G) p, Optimal (weight δ U) u.w := by
    obtain ⟨n,w,h,k⟩ := optimum big r
    exact ⟨⟨n,w,h⟩,k⟩
  choose π spec using ex
  exact ⟨f,π,fun p r => ⟨spec p r,hf _ (spec p r)⟩⟩

theorem consistent_scheme (G : SimpleGraph V) (connected : ∀ x y, G.Reachable x y)
    (big : Good δ U) :
    ∃ π : Scheme G, Consistent π ∧ (∀ p, Optimal (weight δ U) (π p).w) ∧
      ∀ p n (v : Walk (arcs G) p.1 p.2 n), Optimal (weight δ U) v →
        (π p).n = n ∧ ∀ i ≤ n, (π p).w.atV i = v.atV i := by
  obtain ⟨f,π,h⟩ := component_schemes G big
  let r : Scheme G := fun p => π p (connected _ _)
  have opt : ∀ p, Optimal (weight δ U) (r p).w := fun p => (h p _).1
  refine ⟨r,consistent_of_rule r f (fun p => (h p _).2),opt,?_⟩
  intro p n v hv
  obtain ⟨eq,same⟩ := (opt p).unique hv big
  exact ⟨eq,fun i hi => same i (hi.trans eq.ge)⟩

/-- Almost surely, one draw of unordered-pair noise works simultaneously
on all reachable ordered pairs and gives a single canonical subpath rule. -/
theorem random_routes (G : SimpleGraph V) (pos : 0 < δ) (tiny : δ*Fintype.card V < 1) :
    ∀ᵐ U ∂uniform (Sym2 V), (∀ e, 1 < weight δ U e ∧ weight δ U e < 1+δ) ∧
    ∃ (rule : V → V → ℕ → V)
      (π : (p : V × V) → G.Reachable p.1 p.2 → Route (arcs G) (arcs G) p),
      ∀ p r, Optimal (weight δ U) (π p r).w ∧ Canonical rule (π p r).w ∧
        ∀ m (v : Walk (arcs G) p.1 p.2 m), Optimal (weight δ U) v →
          (π p r).n = m ∧ ∀ i ≤ m, (π p r).w.atV i = v.atV i := by
  apply generic_uniform.mono
  rintro U ⟨gen,box⟩
  have good : Good δ U := ⟨pos,tiny,box,gen⟩
  obtain ⟨f,π,h⟩ := component_schemes G good
  refine ⟨?_,f,π,?_⟩
  · intro e
    unfold weight
    exact ⟨lt_add_of_pos_right _ (mul_pos pos (box e).1),
      add_lt_add_right (mul_lt_of_lt_one_right pos (box e).2) _⟩
  intro p r
  refine ⟨(h p r).1,(h p r).2,?_⟩
  intro m v opt
  obtain ⟨e,eq⟩ := (h p r).1.unique opt good
  exact ⟨e,fun i hi => eq i (hi.trans e.ge)⟩

theorem random_consistent (G : SimpleGraph V) (connected : ∀ x y, G.Reachable x y)
    (pos : 0 < δ) (tiny : δ*Fintype.card V < 1) :
    ∀ᵐ U ∂uniform (Sym2 V), ∃ π : Scheme G, Consistent π ∧
      (∀ p, Optimal (weight δ U) (π p).w) ∧
      ∀ p n (v : Walk (arcs G) p.1 p.2 n), Optimal (weight δ U) v →
        (π p).n = n ∧ ∀ i ≤ n, (π p).w.atV i = v.atV i :=
  generic_uniform.mono fun _ h => consistent_scheme G connected ⟨pos,tiny,h.2,h.1⟩
end Better.Noise
