import PathDiscrepancy.Join

/-! Suppressing vertices without identifying two distinct walks on retained
vertices. Every short edge must expand to an equal-cost route with the same
retained endpoints and no other retained sites. -/
namespace PathDiscrepancy.Ordered
variable {V J : Type*} [LinearOrder J] {a : V → V → Prop}
variable {s t x : V} {p q : List V}

theorem increasing_nodup (l : V → J) (p : List V)
    (h : p.IsChain (fun x y => l x < l y)) : p.Nodup := by
  let _ : IsTrans V (fun x y => l x < l y) := ⟨fun _ _ _ h k => lt_trans h k⟩
  have hp := List.isChain_iff_pairwise.mp h
  exact hp.imp (fun {x y} lt eq => (show l x < l y from lt).ne (congrArg l eq))

variable [DecidableEq V] {K : Finset V}

theorem retain_glue (hp : route a s x p) (hq : route a x t q) (hx : x ∈ K) :
    retain K (glue p q) = glue (retain K p) (retain K q) := by
  obtain ⟨b,rfl⟩ := List.getLast?_eq_some_iff.mp hp.2.1
  obtain ⟨c,rfl⟩ := List.head?_eq_some_iff.mp hq.1
  simp [retain,glue,hx]

theorem just_ends (hp : route a s t p) (nd : p.Nodup) (hs : s ∈ K) (ht : t ∈ K)
    (ne : s ≠ t) (ends : ∀ u ∈ p, u ∈ K → u = s ∨ u = t) :
    retain K p = [s,t] := by
  obtain ⟨b,rfl⟩ := List.head?_eq_some_iff.mp hp.1
  cases b with
  | nil => exact (ne (Option.some.inj hp.2.1)).elim
  | cons y b =>
    have last := hp.2.1
    rw [List.getLast?_cons_cons] at last
    obtain ⟨c,eq⟩ := List.getLast?_eq_some_iff.mp last
    rw [eq] at nd ends ⊢
    have h : c.filter (fun x => decide (x ∈ K)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro u hu
      rw [decide_eq_true_eq]
      intro m
      rcases ends u (by simp [hu]) m with rfl | rfl
      · exact (List.nodup_cons.mp nd).1 (by simp [hu])
      · exact (List.nodup_append.mp nd.tail).2.2 _ hu _ (by simp) rfl
    simp [retain,hs,ht,h]

variable {R : Type*} [CommRing R] {b : V → V → Prop} {w d : V → V → R}

structure Substitution (a b : V → V → Prop) (w d : V → V → R) (K : Finset V) : Prop where
  ends : ∀ x y, b x y → x ∈ K ∧ y ∈ K
  edge : ∀ x y, b x y → ∃ p, route a x y p ∧ retain K p = [x,y] ∧ cost w p = d x y

theorem Substitution.walk (h : Substitution a b w d K) (hs : s ∈ K)
    (hp : route b s t p) :
    ∃ r, route a s t r ∧ retain K r = p ∧ cost w r = cost d p := by
  induction p using List.twoStepInduction generalizing s with
  | nil => simp [route] at hp
  | singleton x =>
    have e : x = s := Option.some.inj hp.1
    have f : x = t := Option.some.inj hp.2.1
    subst s t
    exact ⟨[x],⟨rfl,rfl,.singleton _⟩,by simp [retain,hs],rfl⟩
  | cons_cons x y p _ ih =>
    have e : x = s := Option.some.inj hp.1
    subst s
    have xy := (List.isChain_cons_cons.mp hp.2.2).1
    obtain ⟨r,hr,fr,cr⟩ := h.edge _ _ xy
    have hy := (h.ends _ _ xy).2
    obtain ⟨q,hq,fq,cq⟩ := ih y hy (Drawing.tail_route hp)
    exact ⟨glue r q,route_glue hr hq,by rw [retain_glue hr hq hy,fr,fq]; rfl,
      by rw [cost_glue _ hr hq,cr,cq]; rfl⟩

variable [LinearOrder R] [IsStrictOrderedRing R]

theorem Substitution.transfer (h : Substitution a b w d K)
    (pos : ∀ x y, a x y → 0 < w x y) (hs : s ∈ K)
    (hp : uniqueSimple a w s t p) (hq : route b s t q) (nd : q.Nodup)
    (same : cost w p = cost d q) : uniqueSimple b d s t q ∧ retain K p = q := by
  obtain ⟨r,hr,fr,cr⟩ := h.walk hs hq
  have eq : r = p := by
    by_contra ne
    exact (unique_walk pos hp hr ne).ne (same.trans cr.symm)
  subst r
  refine ⟨⟨hq,nd,?_⟩,fr⟩
  intro q' hq' _ ne
  obtain ⟨r,hr,fr',cr'⟩ := h.walk hs hq'
  have diff : r ≠ p := by
    rintro rfl
    exact ne (fr'.symm.trans fr)
  rw [← same,← cr']
  exact unique_walk pos hp hr diff

end PathDiscrepancy.Ordered
