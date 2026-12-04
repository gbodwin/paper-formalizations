import OnlineReachabilityPreservers.FullRowRankSplitting
import OnlineReachabilityPreservers.FullSevenInducedReturns
import OnlineReachabilityPreservers.FullThreeLiteralFeasibility

/-! Full bridge exclusion places no restriction on the graph of induced
two-step returns on a single row. -/

namespace OnlineReachabilityPreservers.SourceAudit

variable {n m : ℕ}

/-- Keep the vertices of the distinguished row in their natural order.
Each designated pair has two returning rows through its own vertex. -/
def privateReturnRows (lo hi : Fin m → Fin n) :
    Option (Fin m × Bool) → List (Fin n ⊕ Fin m)
  | none => List.ofFn Sum.inl
  | some (e, false) => [Sum.inl (hi e), Sum.inr e]
  | some (e, true) => [Sum.inr e, Sum.inl (lo e)]

variable {lo hi : Fin m → Fin n}

private theorem ofFn_idxOf_at {V : Type*} [DecidableEq V] {n : ℕ} {f : Fin n → V}
    (injective : Function.Injective f) (u : Fin n) : (List.ofFn f).idxOf (f u) = u.val := by
  have bound : u.val < (List.ofFn f).length := by simp
  simpa only [List.getElem_ofFn] using (List.nodup_ofFn.mpr injective).idxOf_getElem _ bound

private theorem privateReturnRows_spine {x y : Fin n ⊕ Fin m} :
    BeforeIn (privateReturnRows lo hi) none x y ↔
      ∃ u v : Fin n, x = Sum.inl u ∧ y = Sum.inl v ∧ u < v := by
  have idx := ofFn_idxOf_at (f := (Sum.inl : Fin n → Fin n ⊕ Fin m)) Sum.inl_injective
  constructor
  · intro step
    obtain ⟨u, rfl⟩ := List.mem_ofFn.mp step.1
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp step.2.1
    refine ⟨u, v, rfl, rfl, ?_⟩
    change u.val < v.val
    simpa only [privateReturnRows, idx] using step.2.2
  · rintro ⟨u, v, rfl, rfl, ordered⟩
    exact ⟨List.mem_ofFn.mpr ⟨u, rfl⟩, List.mem_ofFn.mpr ⟨v, rfl⟩,
      by simpa only [privateReturnRows, idx] using (show u.val < v.val from ordered)⟩

private theorem privateReturnRows_into {e : Fin m} {x y : Fin n ⊕ Fin m} :
    BeforeIn (privateReturnRows lo hi) (some (e, false)) x y ↔
      x = Sum.inl (hi e) ∧ y = Sum.inr e := by
  constructor
  · exact listBefore_endpoints_of_pair rfl
  · rintro ⟨rfl, rfl⟩
    simp [BeforeIn, privateReturnRows]

private theorem privateReturnRows_out {e : Fin m} {x y : Fin n ⊕ Fin m} :
    BeforeIn (privateReturnRows lo hi) (some (e, true)) x y ↔
      x = Sum.inr e ∧ y = Sum.inl (lo e) := by
  constructor
  · exact listBefore_endpoints_of_pair rfl
  · rintro ⟨rfl, rfl⟩
    simp [BeforeIn, privateReturnRows]

private theorem privateReturnRows_enters {i : Option (Fin m × Bool)} {e : Fin m}
    {x : Fin n ⊕ Fin m} (step : BeforeIn (privateReturnRows lo hi) i x (Sum.inr e)) :
    i = some (e, false) ∧ x = Sum.inl (hi e) := by
  rcases i with _ | ⟨j, direction⟩
  · obtain ⟨_, _, _, impossible, _⟩ := privateReturnRows_spine.mp step
    cases impossible
  · cases direction
    · obtain ⟨rfl, h⟩ := privateReturnRows_into.mp step
      cases h
      exact ⟨rfl, rfl⟩
    · obtain ⟨_, impossible⟩ := privateReturnRows_out.mp step
      cases impossible

private theorem privateReturnRows_leaves {i : Option (Fin m × Bool)} {e : Fin m}
    {y : Fin n ⊕ Fin m} (step : BeforeIn (privateReturnRows lo hi) i (Sum.inr e) y) :
    i = some (e, true) ∧ y = Sum.inl (lo e) := by
  rcases i with _ | ⟨j, direction⟩
  · obtain ⟨_, _, impossible, _, _⟩ := privateReturnRows_spine.mp step
    cases impossible
  · cases direction
    · obtain ⟨impossible, _⟩ := privateReturnRows_into.mp step
      cases impossible
    · obtain ⟨h, rfl⟩ := privateReturnRows_out.mp step
      cases h
      exact ⟨rfl, rfl⟩

/-- On the main row use twice the vertex position, with each private
vertex ranked by the sum of its two endpoints' positions. Each leg's rank
uses the indicator of its private endpoint. -/
theorem privateReturnRows_hasRowRanks (ordered : ∀ e, lo e < hi e) :
    HasRowRanks (privateReturnRows lo hi) := by
  let rank : Option (Fin m × Bool) → Fin n ⊕ Fin m → ℕ
    | none => Sum.elim (fun v => 2*v.val) (fun e => (lo e).val + (hi e).val)
    | some (e, false) => fun v => if v = Sum.inr e then 1 else 0
    | some (e, true) => fun v => if v = Sum.inr e then 0 else 1
  refine ⟨rank, ?_, ?_⟩
  · intro i x y step
    rcases i with _ | ⟨e, direction⟩
    · obtain ⟨u, v, rfl, rfl, increasing⟩ := privateReturnRows_spine.mp step
      have h : u.val < v.val := increasing
      change 2*u.val < 2*v.val
      omega
    · cases direction
      · obtain ⟨rfl, rfl⟩ := privateReturnRows_into.mp step
        simp [rank]
      · obtain ⟨rfl, rfl⟩ := privateReturnRows_out.mp step
        simp [rank]
  · intro i j x y distinct step
    rcases i with _ | ⟨e, direction⟩
    · rcases j with _ | ⟨f, other⟩
      · exact (distinct rfl).elim
      · have lt : (lo f).val < (hi f).val := ordered f
        cases other
        · obtain ⟨rfl, rfl⟩ := privateReturnRows_into.mp step
          change (lo f).val + (hi f).val ≤ 2*(hi f).val
          omega
        · obtain ⟨rfl, rfl⟩ := privateReturnRows_out.mp step
          change 2*(lo f).val ≤ (lo f).val + (hi f).val
          omega
    · cases direction
      · have avoid : y ≠ Sum.inr e := by
          rintro rfl
          exact distinct (privateReturnRows_enters step).1
        change (if y = Sum.inr e then 1 else 0) ≤ (if x = Sum.inr e then 1 else 0)
        rw [ite_eq_right avoid]
        exact Nat.zero_le _
      · have avoid : x ≠ Sum.inr e := by
          rintro rfl
          exact distinct (privateReturnRows_leaves step).1
        change (if y = Sum.inr e then 0 else 1) ≤ (if x = Sum.inr e then 0 else 1)
        rw [ite_eq_right avoid]
        split <;> decide

/-- Each leg is the only comparison entering or leaving its private
vertex. The row-dependent ranks forbid a full bridge of any size. -/
theorem privateReturnRows_no_bridge (ordered : ∀ e, lo e < hi e) (d : ℕ) :
    IsEmpty (Bridge (BeforeIn (privateReturnRows lo hi)) d) :=
  (privateReturnRows_hasRowRanks ordered).fullFree (d+2) (Nat.le_refl _)

/-- The designated forward pairs are exactly the protected links of
the distinguished row, even with the induced-return requirement. -/
theorem privateReturnRows_inducedLink_iff (ordered : ∀ e, lo e < hi e) {u v : Fin n} :
    fullSevenInducedPathLink (privateReturnRows lo hi) none (Sum.inl u) (Sum.inl v) ↔
      ∃ e, u = lo e ∧ v = hi e := by
  constructor
  · rintro ⟨forward, reverse | ⟨a, c, z, route, _, _, _⟩⟩
    · obtain ⟨j, back⟩ := reverse
      rcases j with _ | ⟨e, direction⟩
      · have increasing : u < v := by simpa using privateReturnRows_spine.mp forward
        have decreasing : v < u := by simpa using privateReturnRows_spine.mp back
        exact (lt_asymm increasing decreasing).elim
      · cases direction
        · cases (privateReturnRows_into.mp back).2
        · cases (privateReturnRows_out.mp back).1
    · rcases a with _ | ⟨e, direction⟩
      · exact (route.cross.left_ne_right rfl).elim
      · cases direction
        · obtain ⟨hiEq, midEq⟩ := privateReturnRows_into.mp route.into_return
          have last := route.cross.step
          rw [midEq] at last
          exact ⟨e, Sum.inl_injective (privateReturnRows_leaves last).2, Sum.inl_injective hiEq⟩
        · cases (privateReturnRows_out.mp route.into_return).1
  · rintro ⟨e, rfl, rfl⟩
    have forward := (privateReturnRows_spine (lo := lo) (hi := hi)).mpr ⟨lo e, hi e, rfl, rfl, ordered e⟩
    have into := (privateReturnRows_into (lo := lo) (hi := hi) (e := e)).mpr ⟨rfl, rfl⟩
    have out := (privateReturnRows_out (lo := lo) (hi := hi) (e := e)).mpr ⟨rfl, rfl⟩
    refine ⟨forward, Or.inr ⟨some (e, false), some (e, true), Sum.inr e, ?_⟩⟩
    refine ⟨⟨⟨by simp, by simp, by simp, into.2.1, forward.1, out⟩, into, forward⟩,
      ?_, ?_, ?_⟩
    · simp [privateReturnRows, (ordered e).ne]
    · simp [privateReturnRows, List.mem_ofFn]
    · simp [privateReturnRows, (ordered e).ne.symm]

/-- There are exactly as many incidences as distinguished vertices
plus four per returning pair. Thus this construction is in the low-mass
regime even when all pairs of the distinguished row are protected. -/
theorem privateReturnRows_mass :
    (∑ i, (privateReturnRows lo hi i).length) = n + 4*m := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp [privateReturnRows, Finset.sum_const, Nat.mul_comm]

/-- With a nonempty distinguished row, this is a literal system of
distinct nonempty simple paths. -/
theorem privateReturnRows_valid (positive : 0<n) :
    Function.Injective (privateReturnRows lo hi) ∧
      ∀ i, privateReturnRows lo hi i ≠ [] ∧ (privateReturnRows lo hi i).Nodup := by
  constructor
  · intro i j eq
    have noMark (e : Fin m) : Sum.inr e ∉ privateReturnRows lo hi none := by
      simp [privateReturnRows, List.mem_ofFn]
    have hasMark (e : Fin m) (direction : Bool) :
        Sum.inr e ∈ privateReturnRows lo hi (some (e, direction)) := by
      cases direction <;> simp [privateReturnRows]
    rcases i with _ | ⟨e, a⟩ <;> rcases j with _ | ⟨f, b⟩
    · rfl
    · exact (noMark f (eq ▸ hasMark f b)).elim
    · exact (noMark e (eq ▸ hasMark e a)).elim
    · cases a <;> cases b <;> simp_all [privateReturnRows]
  · rintro (_ | ⟨e, direction⟩)
    · refine ⟨?_, List.nodup_ofFn.mpr Sum.inl_injective⟩
      intro empty
      have length := congrArg List.length empty
      simp [privateReturnRows, positive.ne'] at length
    · cases direction <;> simp [privateReturnRows]

/-- Even one common vertex per pair of rows imposes no restriction on
the prescribed return links. -/
theorem privateReturnRows_unique_intersections (ordered : ∀ e, lo e < hi e)
    {i j : Option (Fin m × Bool)} (apart : i ≠ j) {x y : Fin n ⊕ Fin m}
    (xi : x ∈ privateReturnRows lo hi i) (xj : x ∈ privateReturnRows lo hi j)
    (yi : y ∈ privateReturnRows lo hi i) (yj : y ∈ privateReturnRows lo hi j) : x = y := by
  have noMark (e : Fin m) : Sum.inr e ∉ privateReturnRows lo hi none := by
    simp [privateReturnRows, List.mem_ofFn]
  have side {e : Fin m} {direction : Bool} {v : Fin n ⊕ Fin m}
      (on : v ∈ privateReturnRows lo hi (some (e, direction))) :
      v = Sum.inl (if direction then lo e else hi e) ∨ v = Sum.inr e := by
    cases direction
    · simpa [privateReturnRows] using on
    · simpa [privateReturnRows, or_comm] using on
  have sharedMark {e f : Fin m} {a b : Bool} {u : Fin n}
      (apart : (some (e,a) : Option (Fin m × Bool)) ≠ some (f,b))
      (mark : Sum.inr e ∈ privateReturnRows lo hi (some (f,b)))
      (onI : Sum.inl u ∈ privateReturnRows lo hi (some (e,a)))
      (onJ : Sum.inl u ∈ privateReturnRows lo hi (some (f,b))) : False := by
    have same : e = f := by simpa using side mark
    subst f
    have eqI : u = if a then lo e else hi e := by simpa using side onI
    have eqJ : u = if b then lo e else hi e := by simpa using side onJ
    have dirs : a ≠ b := fun h => apart (by rw [h])
    cases a <;> cases b
    · exact dirs rfl
    · exact (ordered e).ne (eqJ.symm.trans eqI)
    · exact (ordered e).ne (eqI.symm.trans eqJ)
    · exact dirs rfl
  rcases i with _ | ⟨e,a⟩ <;> rcases j with _ | ⟨f,b⟩
  · exact (apart rfl).elim
  · rcases side xj with rfl | rfl <;> rcases side yj with rfl | rfl
    · rfl
    · exact (noMark _ yi).elim
    · exact (noMark _ xi).elim
    · rfl
  · rcases side xi with rfl | rfl <;> rcases side yi with rfl | rfl
    · rfl
    · exact (noMark _ yj).elim
    · exact (noMark _ xj).elim
    · rfl
  · rcases side xi with rfl | rfl <;> rcases side yi with rfl | rfl
    · rfl
    · exact (sharedMark apart yj xi xj).elim
    · exact (sharedMark apart xj yi yj).elim
    · rfl

/-- Any simple graph on the distinguished ordered vertices can be
specified by its forward pairs. Its induced return links occur in
a literal system excluding full bridges of every size. -/
theorem exists_fullFreeRows_with_prescribed_return_links {n : ℕ} (positive : 0<n)
    (pairs : Finset (Fin n × Fin n)) (ordered : ∀ e ∈ pairs, e.1 < e.2) :
    ∃ rows : Option (Fin pairs.card × Bool) → List (Fin n ⊕ Fin pairs.card),
      rows none = List.ofFn Sum.inl ∧
      Function.Injective rows ∧ (∀ i, rows i≠[] ∧ (rows i).Nodup) ∧
      (∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y) ∧
      (∑ i, (rows i).length) = n + 4*pairs.card ∧
      (∀ d, IsEmpty (Bridge (BeforeIn rows) d)) ∧
      ∀ u v : Fin n, fullSevenInducedPathLink rows none (Sum.inl u) (Sum.inl v) ↔ (u,v) ∈ pairs := by
  let edge := pairs.equivFin.symm
  let lo (e : Fin pairs.card) := (edge e).val.1
  let hi (e : Fin pairs.card) := (edge e).val.2
  have forward (e : Fin pairs.card) : lo e < hi e := ordered _ (edge e).property
  obtain ⟨distinct, valid⟩ := privateReturnRows_valid (lo := lo) (hi := hi) positive
  refine ⟨privateReturnRows lo hi, rfl, distinct, valid,
    fun i j x y => privateReturnRows_unique_intersections forward (i := i) (j := j) (x := x) (y := y),
    privateReturnRows_mass,
    privateReturnRows_no_bridge forward, ?_⟩
  intro u v
  rw [privateReturnRows_inducedLink_iff forward]
  constructor
  · rintro ⟨e,rfl,rfl⟩
    exact (edge e).property
  · intro on
    let e := pairs.equivFin ⟨(u,v), on⟩
    have named : edge e = ⟨(u,v), on⟩ := pairs.equivFin.symm_apply_apply _
    exact ⟨e, (congrArg (fun z : pairs => z.val.1) named).symm,
      (congrArg (fun z : pairs => z.val.2) named).symm⟩

end OnlineReachabilityPreservers.SourceAudit
