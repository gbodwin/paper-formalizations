import LocalError.LightEstimate

namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} [DecidableEq V] {N : Network V} {s u t : V}
  {H : Finset (Sym2 V)} {c : ℝ}

/-- At a failed visit, no positive-cost prefix or suffix has already
been bought. Earlier only needs to cover strictly shorter walks with
no larger peak. Taking either outside walk to be one edge gives
the endpoint observation of v2 L1178–1185. -/
theorem exposed (l : N.G.Walk s u) (r : N.G.Walk u t) (hc : 0 ≤ c)
    (hs : N.Short (l.append r))
    (bad : ¬N.Route H s t (N.cost (l.append r) + c*N.peak (l.append r)))
    (earlier : ∀ x y (q : N.G.Walk x y), N.Short q →
      N.peak q ≤ N.peak (l.append r) → N.cost q < N.cost (l.append r) →
      N.Route H x y (N.cost q + c*N.peak q)) :
    (0 < N.cost l → ¬ Uses H l) ∧ (0 < N.cost r → ¬ Uses H r) := by
  have bound {x y : V} (q : N.G.Walk x y) (h : ∀ e ∈ q.edges, e ∈ (l.append r).edges) :
      N.peak q ≤ N.peak (l.append r) := by
    change q.edges.toFinset.fold max 0 N.w ≤ _
    rw [fold_max_le]
    exact ⟨(peak_bound _).1,fun e he => (peak_bound _).2 _ (h e (List.mem_toFinset.mp he))⟩
  constructor
  · intro hl hu
    have hp := bound r (by intro e he; simp [he])
    have hr := earlier u t r (Short.right l r hs) hp (by rw [cost_append]; linarith)
    apply bad
    apply ((show N.Route H s u (N.cost l) from ⟨l,hu,le_rfl⟩).trans hr).weaken
    rw [cost_append,add_assoc]
    exact add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp hc))
  · intro hr hu
    have hp := bound l (by intro e he; simp [he])
    have hl := earlier s u l (Short.left l r hs) hp (by rw [cost_append]; linarith)
    apply bad
    apply (hl.trans (show N.Route H u t (N.cost r) from ⟨r,hu,le_rfl⟩)).weaken
    rw [cost_append]
    linarith [mul_le_mul_of_nonneg_left hp hc]

/-- A minimum-peak shortest walk for each ordered pair. No uniqueness
or globally consistent tie convention is assumed. -/
structure Family (N : Network V) where
  path : (z : V × V) → N.G.Walk z.1 z.2
  short : ∀ z, N.Short (path z)
  low : ∀ z (q : N.G.Walk z.1 z.2), N.Short q → N.peak (path z) ≤ N.peak q

/-- Choosing first by peak and then by distance supplies exactly the
earlier-route hypothesis. This applies also when the subpath is tied. -/
theorem Family.earlier (f : Family N) (Q : Finset (V × V)) (z : V × V)
    (order : ∀ y ∈ Q, N.peak (f.path y) ≤ N.peak (f.path z) →
      N.cost (f.path z) ≤ N.cost (f.path y))
    (done : ∀ y ∉ Q, N.Good H y c)
    (x y : V) (q : N.G.Walk x y) (hq : N.Short q)
    (hp : N.peak q ≤ N.peak (f.path z)) (hd : N.cost q < N.cost (f.path z)) :
    N.Route H x y (N.cost q + c*N.peak q) := by
  apply done (x,y) _ q hq
  intro h
  exact hd.not_ge ((order _ h ((f.low (x,y) q hq).trans hp)).trans (f.short (x,y) q))

theorem Family.nextPair (f : Family N) {Q : Finset (V × V)} (h : Q.Nonempty) :
    ∃ z ∈ Q, (∀ y ∈ Q, N.peak (f.path z) ≤ N.peak (f.path y)) ∧
      ∀ y ∈ Q, N.peak (f.path y) ≤ N.peak (f.path z) → N.cost (f.path z) ≤ N.cost (f.path y) := by
  obtain ⟨a,ha,hm⟩ := exists_min_image Q (fun y => N.peak (f.path y)) h
  let R := Q.filter (fun y => N.peak (f.path y) ≤ N.peak (f.path a))
  obtain ⟨z,hz,hs⟩ := exists_min_image R (fun y => N.cost (f.path y))
    ⟨a,mem_filter.mpr ⟨ha,le_rfl⟩⟩
  obtain ⟨hz,hp⟩ := mem_filter.mp hz
  exact ⟨z,hz,fun y hy => hp.trans (hm y hy),fun y hy he =>
    hs y (mem_filter.mpr ⟨hy,he.trans hp⟩)⟩

end LocalError.Network
