import OnlineReachabilityPreservers.DensityRectanglePathCleaning

/-! Two-coordinate concentration at a maximum of a normalized power. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
variable {E A B : Type*} [DecidableEq A] [DecidableEq B]
variable {S : Finset E} {f : E → A} {g : E → B} {d : ℕ}

/-- An incidence restriction pays for its loss of occupied coordinates. -/
def ProjectionPowerBound (S : Finset E) (f : E → A) (e : ℕ) : Prop :=
  ∀ T ⊆ S, T.card^e * (S.image f).card ≤ S.card^e * (T.image f).card

/-- Above 4^d times the mean, the fibers carry at most one quarter
of the mass when the (d+1)-st power is controlled. -/
theorem projection_power_tail (pos : 0 < d) (bound : ProjectionPowerBound S f (d+1)) :
    ∃ R ⊆ S, 4*R.card ≤ S.card ∧
      ∀ x ∈ S, x ∉ R → (S.image f).card * projectionFiberCard S f (f x) ≤ 4^d*S.card := by
  classical
  let N := (S.image f).card
  let R := S.filter fun x => 4^d*S.card < N * projectionFiberCard S f (f x)
  have sub : R ⊆ S := filter_subset _ _
  refine ⟨R,sub,?_,fun x on off => le_of_not_gt fun h => off (mem_filter.mpr ⟨on,h⟩)⟩
  by_cases active : R.Nonempty
  · have hN : 0 < N := card_pos.mpr ((active.mono sub).image f)
    have hr : 0 < R.card := card_pos.mpr active
    have hs : 0 < S.card := card_pos.mpr (active.mono sub)
    have hits : (S.filter fun x => f x ∈ R.image f) = R := by
      ext x
      constructor
      · intro h
        obtain ⟨on,eq⟩ := mem_filter.mp h
        obtain ⟨y,hy,same⟩ := mem_image.mp eq
        exact mem_filter.mpr ⟨on,same ▸ (mem_filter.mp hy).2⟩
      · exact fun h => mem_filter.mpr ⟨sub h,mem_image_of_mem f h⟩
    have weigh : (R.image f).card * (4^d*S.card) ≤ N * R.card := calc
      _ = ∑ _y ∈ R.image f, 4^d*S.card := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ y ∈ R.image f, N * projectionFiberCard S f y := by
        apply sum_le_sum
        intro y hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        exact (mem_filter.mp hx).2.le
      _ = _ := by
        rw [← mul_sum]
        unfold projectionFiberCard
        rw [sum_card_fiberwise_eq_card_filter,hits]
    apply (Nat.pow_le_pow_iff_left pos.ne').mp
    apply Nat.le_of_mul_le_mul_right _ (show 0 < R.card*N*S.card by positivity)
    calc
      _ = (R.card^(d+1)*N)*(4^d*S.card) := by rw [mul_pow,pow_succ]; ring
      _ ≤ (S.card^(d+1)*(R.image f).card)*(4^d*S.card) :=
        Nat.mul_le_mul_right _ (bound R sub)
      _ = S.card^(d+1)*((R.image f).card*(4^d*S.card)) := by ring
      _ ≤ S.card^(d+1)*(N*R.card) := Nat.mul_le_mul_left _ weigh
      _ = _ := by rw [pow_succ]; ring
  · simp [not_nonempty_iff_eq_empty.mp active]

private theorem weak_of_tail {R T : Finset E} {C : ℕ}
    (inside : T ⊆ S) (mass : S.card ≤ 2*T.card)
    (apart : ∀ x ∈ T, x ∉ R)
    (tail : ∀ x ∈ S, x ∉ R → (S.image f).card * projectionFiberCard S f (f x) ≤ C*S.card) :
    ProjectionWeakUniform T f (2*C) := by
  intro y
  by_cases hit : (T.filter fun x => f x=y).Nonempty
  · obtain ⟨x,h⟩ := hit
    obtain ⟨on,rfl⟩ := mem_filter.mp h
    calc
      _ ≤ (S.image f).card * projectionFiberCard S f (f x) :=
        Nat.mul_le_mul (card_le_card (image_mono f inside)) (card_le_card (filter_subset_filter _ inside))
      _ ≤ C*S.card := tail _ (inside on) (apart _ on)
      _ ≤ C*(2*T.card) := Nat.mul_le_mul_left _ mass
      _ = _ := by ring
  · simp [projectionFiberCard,not_nonempty_iff_eq_empty.mp hit]

theorem two_power_tail_trim (pos : 0 < d) (first : ProjectionPowerBound S f (d+1))
    (second : ProjectionPowerBound S g (d+1)) :
    ∃ T ⊆ S, S.card ≤ 2*T.card ∧ ProjectionWeakUniform T f (2*4^d) ∧
      ProjectionWeakUniform T g (2*4^d) := by
  classical
  obtain ⟨R,rsub,rcap,rt⟩ := projection_power_tail pos first
  obtain ⟨V,vsub,vcap,vt⟩ := projection_power_tail pos second
  let T := S \ (R ∪ V)
  have sub : T ⊆ S := sdiff_subset
  have mass : S.card ≤ 2*T.card := by
    have eq : T.card+(R ∪ V).card = S.card := card_sdiff_add_card_eq_card (union_subset rsub vsub)
    have := card_union_le R V
    omega
  exact ⟨T,sub,mass,weak_of_tail sub mass (fun _ h r => (mem_sdiff.mp h).2 (mem_union_left _ r)) rt,
    weak_of_tail sub mass (fun _ h v => (mem_sdiff.mp h).2 (mem_union_right _ v)) vt⟩

private theorem power_bound_first {T : Finset E} (active : T.Nonempty)
    (optimal : ∀ U ⊆ T, U.Nonempty →
      U.card^3*((T.image f).card*(T.image g).card) ≤ T.card^3*((U.image f).card*(U.image g).card)) :
    ProjectionPowerBound T f 3 := by
  intro U sub
  by_cases hit : U.Nonempty
  · apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr (active.image g))
    rw [mul_assoc,mul_assoc]
    exact (optimal U sub hit).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (card_le_card (image_mono g sub))))
  · simp [not_nonempty_iff_eq_empty.mp hit]

private theorem weak_support_size {T : Finset E} {C : ℕ}
    (weak : ProjectionWeakUniform S f C) (sub : T ⊆ S) :
    T.card*(S.image f).card ≤ C*S.card*(T.image f).card := by
  calc
    _ = ∑ y ∈ T.image f, (S.image f).card * projectionFiberCard T f y := by
      rw [← mul_sum,mul_comm T.card]
      exact congrArg (_ * ·) (card_eq_sum_card_image f T)
    _ ≤ ∑ _y ∈ T.image f, C*S.card := by
      apply sum_le_sum
      intro y _
      exact (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter (fun x => f x=y) sub))).trans (weak y)
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

/-- A cubic optimum controls each projection separately and retains
the score of the entire set. -/
theorem exists_cubic_projection_optimum (active : S.Nonempty) (f : E → A) (g : E → B) :
    ∃ T ⊆ S, T.Nonempty ∧
      S.card^3*((T.image f).card*(T.image g).card) ≤ T.card^3*((S.image f).card*(S.image g).card) ∧
      ProjectionPowerBound T f 3 ∧ ProjectionPowerBound T g 3 := by
  classical
  let pool := S.powerset.filter Finset.Nonempty
  have full : S ∈ pool := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),active⟩
  let den (U : Finset E) := (U.image f).card*(U.image g).card
  let score (U : Finset E) : ℚ := (U.card:ℚ)^3 / den U
  obtain ⟨T,inside,best⟩ := exists_max_image pool score ⟨S,full⟩
  obtain ⟨ts,hit⟩ := mem_filter.mp inside
  have sub := mem_powerset.mp ts
  have pd {U : Finset E} (h : U.Nonempty) : 0 < (den U : ℚ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (card_pos.mpr (h.image f)) (card_pos.mpr (h.image g)))
  have optimal (U : Finset E) (us : U ⊆ S) (h : U.Nonempty) :
      U.card^3*den T ≤ T.card^3*den U := by
    have x := (div_le_div_iff₀ (pd h) (pd hit)).mp (best U (mem_filter.mpr ⟨mem_powerset.mpr us,h⟩))
    exact_mod_cast x
  refine ⟨T,sub,hit,optimal S (Subset.refl _) active,power_bound_first (g := g) hit (fun U ut => optimal U (ut.trans sub)),
    power_bound_first (g := f) hit ?_⟩
  · intro U ut h
    rw [mul_comm (T.image g).card,mul_comm (U.image g).card]
    exact optimal U (ut.trans sub) h

/-- On a weakly uniform set, maximizing the cube of the mass divided
by the product of support sizes retains at least a 1/C² share. -/
theorem weak_uniform_cubic_refinement {C : ℕ} (active : S.Nonempty)
    (first : ProjectionWeakUniform S f C) (second : ProjectionWeakUniform S g C) :
    ∃ T ⊆ S, S.card ≤ C^2*T.card ∧ ProjectionPowerBound T f 3 ∧ ProjectionPowerBound T g 3 := by
  obtain ⟨T,sub,hit,score,tf,tg⟩ := exists_cubic_projection_optimum active f g
  let den (U : Finset E) := (U.image f).card*(U.image g).card
  refine ⟨T,sub,?_,tf,tg⟩
  · have hs := card_pos.mpr active
    have hd : 0 < den T := Nat.mul_pos (card_pos.mpr (hit.image f)) (card_pos.mpr (hit.image g))
    apply Nat.le_of_mul_le_mul_right _ (show 0 < S.card^2*den T by positivity)
    calc
      _ = S.card^3*den T := by ring
      _ ≤ T.card^3*den S := score
      _ = T.card*((T.card*(S.image f).card)*(T.card*(S.image g).card)) := by unfold den; ring
      _ ≤ T.card*((C*S.card*(T.image f).card)*(C*S.card*(T.image g).card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (weak_support_size first sub) (weak_support_size second sub))
      _ = _ := by unfold den; ring

/-- For each fixed exponent the cost here is independent of the
number of incidences or the two budgets. -/
theorem power_bound_uniform_extraction (active : S.Nonempty) (pos : 0 < d)
    (first : ProjectionPowerBound S f (d+1)) (second : ProjectionPowerBound S g (d+1)) :
    ∃ T ⊆ S, S.card ≤ (4*(2*4^d)^2)*T.card ∧
      ProjectionWeakUniform T f 64 ∧ ProjectionWeakUniform T g 64 := by
  obtain ⟨R,sub,retain,rf,rg⟩ := two_power_tail_trim pos first second
  have rp : R.Nonempty := card_pos.mp (by have := card_pos.mpr active; omega)
  obtain ⟨U,inside,mass,uf,ug⟩ := weak_uniform_cubic_refinement rp rf rg
  obtain ⟨T,tu,half,tf,tg⟩ := two_power_tail_trim (d := 2) (by decide) uf ug
  refine ⟨T,tu.trans (inside.trans sub),?_,fun y => (tf y).trans
    (Nat.mul_le_mul_right _ (by decide)),fun y => (tg y).trans (Nat.mul_le_mul_right _ (by decide))⟩
  calc
    _ ≤ 2*((2*4^d)^2*(2*T.card)) := retain.trans (Nat.mul_le_mul_left _
      (mass.trans (Nat.mul_le_mul_left _ half)))
    _ = _ := by ring


variable {n p k : ℕ} {half : Bool}

/-- Arbitrary incidence restrictions can use their exact occupied
supports, including when the arrival order matters. -/
theorem power_restrict_incidences (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (allowed : localOrderAdmissible half k paths)
    (T : Finset (Fin p × Fin n)) (within : T ⊆ pieceIncidences paths univ) :
    ∃ rows : Fin (T.image Prod.fst).card → List (Fin (T.image Prod.snd).card),
      (∀ i, (rows i).Nodup) ∧ localOrderAdmissible half k rows ∧
      (∑ i, (rows i).length) = T.card := by
  classical
  let S := pieceIncidences paths univ
  let A := T.image Prod.snd
  let B := T.image Prod.fst
  let rows := erasePieceIncidences paths (S \ T)
  have sub (i : Fin p) : (rows i).Sublist (paths i) := erasePieceIncidences_sublist _ _ _
  have rowSimple (i : Fin p) : (rows i).Nodup := (sub i).nodup (simple i)
  have inside : pieceIncidences rows univ = T := by
    dsimp only [rows]
    rw [pieceIncidences_erase,show pieceIncidences paths univ = S from rfl,sdiff_sdiff_right_self]
    exact inter_eq_right.mpr within
  have hits (i : Fin p) (v : Fin n) (on : v ∈ rows i) : (i,v) ∈ T :=
    inside ▸ mem_pieceIncidences.mpr ⟨mem_univ _,on⟩
  let restricted := restrictListPaths rows A B
  have simple' (i : B) : (restricted i).Nodup := restrictListPath_nodup (rowSimple i.val) A
  have legalRows := localOrderAdmissible_of_sublist simple sub allowed
  have legal' : localOrderAdmissible half k restricted := by
    cases half
    · exact restrictListPaths_fullFree rowSimple legalRows A B
    · exact restrictListPaths_halfFree rowSimple legalRows A B
  have rowCount (i : B) : (restricted i).length = projectionFiberCard T Prod.fst i.val := by
    have all : (rows i.val).toFinset ⊆ A := fun v on => mem_image_of_mem Prod.snd
      (hits _ _ (List.mem_toFinset.mp on))
    change (restrictListPath (rows i.val) A).length = _
    rw [restrictListPath_length (rowSimple i.val),inter_eq_left.mpr all,← inside,projectionFiberCard_row]
  have mass : (∑ i : B, (restricted i).length) = T.card := by
    simp_rw [rowCount]
    rw [B.sum_coe_sort]
    exact (card_eq_sum_card_image Prod.fst T).symm
  change ∃ rows : Fin B.card → List (Fin A.card), _
  rw [← Fintype.card_coe B,← Fintype.card_coe A]
  obtain ⟨simp',legal,total,_⟩ := relabelListPathsFin_spec restricted simple' legal'
  exact ⟨_,simp',legal,total.trans mass⟩

/-- A record value of mass^e/(vertices · rows) among smaller budgets.
The comparison is integral and includes the current budgets. -/
def PowerBudgetRecord (half : Bool) (k e n p M : ℕ) : Prop :=
  ∀ v ≤ n, ∀ q ≤ p, 0 < v → 0 < q → ∀ rows : Fin q → List (Fin v),
    (∀ i, (rows i).Nodup) → localOrderAdmissible half k rows →
    (∑ i, (rows i).length)^e * (n*p) ≤ M^e * (v*q)

theorem power_record_projections {e : ℕ} (pos : 0 < e) (hn : 0 < n) (hp : 0 < p)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths)
    (record : PowerBudgetRecord half k e n p (∑ i, (paths i).length)) :
    ProjectionPowerBound (pieceIncidences paths univ) Prod.fst e ∧
    ProjectionPowerBound (pieceIncidences paths univ) Prod.snd e := by
  let S := pieceIncidences paths univ
  have equal : S.card = ∑ i, (paths i).length := pieceIncidences_card simple univ
  have both (T : Finset (Fin p × Fin n)) (sub : T ⊆ S) :
      T.card^e * (n*p) ≤ S.card^e*((T.image Prod.snd).card*(T.image Prod.fst).card) := by
    by_cases active : T.Nonempty
    · obtain ⟨rows,ss,ok,mass⟩ := power_restrict_incidences paths simple allowed T sub
      have bound := record _ (by simpa using card_le_univ (T.image Prod.snd))
        _ (by simpa using card_le_univ (T.image Prod.fst))
        (card_pos.mpr (active.image Prod.snd)) (card_pos.mpr (active.image Prod.fst)) rows ss ok
      rwa [mass,← equal] at bound
    · simp [not_nonempty_iff_eq_empty.mp active,zero_pow pos.ne']
  constructor
  · intro T sub
    apply Nat.le_of_mul_le_mul_left _ hn
    calc
      _ ≤ n*(T.card^e*p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (by simpa using card_le_univ (S.image Prod.fst)))
      _ = T.card^e*(n*p) := by ring
      _ ≤ _ := (both T sub).trans (by
        rw [mul_left_comm n]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by simpa using card_le_univ (T.image Prod.snd))))
  · intro T sub
    apply Nat.le_of_mul_le_mul_right _ hp
    calc
      _ ≤ T.card^e*n*p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (by simpa using card_le_univ (S.image Prod.snd)))
      _ = T.card^e*(n*p) := by ring
      _ ≤ _ := (both T sub).trans (by
        rw [mul_assoc (S.card^e) (T.image Prod.snd).card p]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by simpa using card_le_univ (T.image Prod.fst))))

set_option maxHeartbeats 800000 in
/-- At a record budget pair, the factor-four output-average conclusion
has a loss depending only on the exponent, at every cutoff. -/
theorem power_record_cleaning (pos : 0 < d) (hn : 0 < n) (hp : 0 < p)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (record : PowerBudgetRecord half k (d+1) n p (∑ i, (paths i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ rows : Fin q → List (Fin v),
      (∀ i, (rows i).Nodup) ∧ localOrderAdmissible half k rows ∧
      M ≤ (25600*(4*(2*4^d)^2))*(∑ i, (rows i).length) ∧
      (∑ i, (rows i).length) ≤ M ∧ listOutputAverageCaps rows := by
  intro M
  let S := pieceIncidences paths univ
  let C := 4*(2*4^d)^2
  have equal : S.card = M := pieceIncidences_card simple univ
  have active : S.Nonempty := card_pos.mp (equal.symm ▸ hn.trans_le dense)
  obtain ⟨first,second⟩ := power_record_projections (Nat.succ_pos d) hn hp paths simple allowed record
  obtain ⟨T,sub,retain,rows,vertices⟩ := power_bound_uniform_extraction active pos first second
  have mass : M ≤ C*T.card := equal.symm.trans_le retain
  have hit : T.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (lt_of_lt_of_le (hn.trans_le dense) mass))
  by_cases low : M ≤ (25600*C)*max n p
  · exact regularization_list_output_average_of_linear_mass_with_factor half hn hp dense long low
  have large {X : Type} [DecidableEq X] (f : Fin p × Fin n → X) (size : (T.image f).card ≤ max n p) :
      25600 ≤ (T.card:ℝ)/(T.image f).card := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr (hit.image f)))).mpr
    have claim : 25600*(T.image f).card ≤ T.card := by
      by_contra! small
      apply low
      calc
        _ ≤ C*T.card := mass
        _ ≤ C*(25600*max n p) := Nat.mul_le_mul_left _ (small.le.trans (Nat.mul_le_mul_left _ size))
        _ = _ := by ring
    exact_mod_cast claim
  obtain ⟨v,hv,q,hq,out,ok,free,keep,under,caps⟩ :=
    exists_output_caps_from_weak_incidence_region half paths simple allowed T sub hit
      (by unfold C; positivity : 0 < C) mass ((card_le_card sub).trans_eq equal) rows vertices
      (large Prod.fst ((by simpa using card_le_univ (T.image Prod.fst) : (T.image Prod.fst).card ≤ p).trans
        (le_max_right _ _)))
      (large Prod.snd ((by simpa using card_le_univ (T.image Prod.snd) : (T.image Prod.snd).card ≤ n).trans
        (le_max_left _ _)))
  exact ⟨v,hv,q,hq,out,ok,free,keep.trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right C (by decide : 1024 ≤ 25600))),under,caps⟩

/-- Every positive budget rectangle contains a record. The selected
maximum competes with every family in the rectangle after normalization. -/
theorem exists_power_budget_record (half : Bool) (k e : ℕ) (hn : 0 < n) (hp : 0 < p) :
    ∃ v ≤ n, ∃ q ≤ p, 0 < v ∧ 0 < q ∧ ∃ paths : Fin q → List (Fin v),
      (∀ i, (paths i).Nodup) ∧ localOrderAdmissible half k paths ∧
      (∀ other : Fin q → List (Fin v), (∀ i, (other i).Nodup) →
        localOrderAdmissible half k other → (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      v ≤ ∑ i, (paths i).length ∧ q ≤ ∑ i, (paths i).length ∧
      PowerBudgetRecord half k e v q (∑ i, (paths i).length) ∧
      ∀ a ≤ n, ∀ b ≤ p, 0 < a → 0 < b → ∀ rows : Fin b → List (Fin a),
        (∀ i, (rows i).Nodup) → localOrderAdmissible half k rows →
        (∑ i, (rows i).length)^e*(v*q) ≤ (∑ i, (paths i).length)^e*(a*b) := by
  classical
  have value (a b : ℕ) : ∃ M : ℕ, 0 < a → 0 < b → ∃ rows : Fin b → List (Fin a),
      (∀ i, (rows i).Nodup) ∧ localOrderAdmissible half k rows ∧
      (∀ other : Fin b → List (Fin a), (∀ i, (other i).Nodup) →
        localOrderAdmissible half k other → (∑ i, (other i).length) ≤ ∑ i, (rows i).length) ∧
      a ≤ ∑ i, (rows i).length ∧ b ≤ ∑ i, (rows i).length ∧ (∑ i, (rows i).length) = M := by
    by_cases ok : 0 < a ∧ 0 < b
    · obtain ⟨rows,ss,legal,top,da,db⟩ := localOrderExtremal_isDense a b k half ok.1 ok.2
      exact ⟨_,fun _ _ => ⟨rows,ss,legal,top,da,db,rfl⟩⟩
    exact ⟨0,fun ha hb => (ok ⟨ha,hb⟩).elim⟩
  choose H spec using value
  let pool := (Icc 1 n) ×ˢ (Icc 1 p)
  have hit : (n,p) ∈ pool := mem_product.mpr ⟨mem_Icc.mpr ⟨hn,le_rfl⟩,mem_Icc.mpr ⟨hp,le_rfl⟩⟩
  let score (x : ℕ × ℕ) : ℚ := (H x.1 x.2:ℚ)^e / ((x.1*x.2:ℕ):ℚ)
  obtain ⟨⟨v,q⟩,inPool,opt⟩ := exists_max_image pool score ⟨_,hit⟩
  obtain ⟨pv,hv⟩ := mem_Icc.mp (mem_product.mp inPool).1
  obtain ⟨pq,hq⟩ := mem_Icc.mp (mem_product.mp inPool).2
  obtain ⟨paths,ss,legal,top,dense,long,eq⟩ := spec v q pv pq
  have bound (a : ℕ) (ha : a ≤ n) (b : ℕ) (hb : b ≤ p) (pa : 0 < a) (pb : 0 < b)
      (rows : Fin b → List (Fin a)) (simple : ∀ i, (rows i).Nodup) (free : localOrderAdmissible half k rows) :
      (∑ i, (rows i).length)^e*(v*q) ≤ (∑ i, (paths i).length)^e*(a*b) := by
    obtain ⟨other,_,_,high,_,_,total⟩ := spec a b pa pb
    have inside : (a,b) ∈ pool := mem_product.mpr ⟨mem_Icc.mpr ⟨pa,ha⟩,mem_Icc.mpr ⟨pb,hb⟩⟩
    have ratio := (div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos pa pb) : (0:ℚ) < ↑(a*b))
      (Nat.cast_pos.mpr (Nat.mul_pos pv pq) : (0:ℚ) < ↑(v*q))).mp (opt _ inside)
    rw [eq]
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ((high rows simple free).trans_eq total) _)).trans ?_
    exact_mod_cast ratio
  exact ⟨v,hv,q,hq,pv,pq,paths,ss,legal,top,dense,long,
    fun a ha b hb => bound a (ha.trans hv) b (hb.trans hq),bound⟩

private theorem power_loss_linear {a b m : ℕ} (split : a+b=m) (d : ℕ) :
    m^(d+1) ≤ a^(d+1)+(d+1)*b*m^d := by
  induction d with
  | zero => simpa using split.symm.le
  | succ d ih =>
    calc
      m^(d+1+1) = m^(d+1)*m := pow_succ _ _
      _ ≤ (a^(d+1)+(d+1)*b*m^d)*m := Nat.mul_le_mul_right _ ih
      _ = a^(d+1+1)+a^(d+1)*b+(d+1)*b*m^(d+1) := by rw [← split]; ring
      _ ≤ a^(d+1+1)+m^(d+1)*b+(d+1)*b*m^(d+1) :=
        Nat.add_le_add_right (Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)) _) _
      _ = _ := by ring

/-- Deleting one coordinate value at a power record gives a lower
bound for each fiber, including values outside the occupied support. -/
theorem power_minimum_fiber [Fintype A] (active : S.Nonempty)
    (bound : ∀ T ⊆ S, T.card^(d+1)*Fintype.card A ≤ S.card^(d+1)*(T.image f).card)
    (y : A) : S.card ≤ (d+1)*Fintype.card A*projectionFiberCard S f y := by
  classical
  let T := S.filter fun x => f x ≠ y
  let b := projectionFiberCard S f y
  let N := Fintype.card A
  have split : T.card+b = S.card := by
    simpa [T,b,projectionFiberCard,add_comm] using
      card_filter_add_card_filter_not (s := S) (fun x => f x = y)
  have sub : T.image f ⊆ univ.erase y := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_erase.mpr ⟨(mem_filter.mp hx).2,mem_univ _⟩
  have count : (T.image f).card+1 ≤ N :=
    (Nat.add_le_add_right (card_le_card sub) 1).trans_eq
      ((card_erase_add_one (mem_univ y)).trans card_univ)
  have hs := card_pos.mpr active
  have budget : T.card^(d+1)*N + S.card^(d+1) ≤ S.card^(d+1)*N := calc
    _ ≤ S.card^(d+1)*(T.image f).card + S.card^(d+1) :=
      Nat.add_le_add_right (bound T (filter_subset _ _)) _
    _ ≤ _ := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ count
  have diff := Nat.mul_le_mul_right N (power_loss_linear split d)
  have remain : S.card^(d+1) ≤ (d+1)*b*S.card^d*N := by
    rw [add_mul] at diff
    exact Nat.le_of_add_le_add_left (budget.trans diff)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < S.card^d by positivity)
  calc
    S.card*S.card^d = S.card^(d+1) := (pow_succ' _ _).symm
    _ ≤ _ := remain
    _ = _ := by change _ = (d+1)*N*b*S.card^d; ring

theorem power_record_row_floor (hn : 0 < n)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (dense : n ≤ ∑ i, (paths i).length)
    (record : PowerBudgetRecord half k (d+1) n p (∑ i, (paths i).length)) (i : Fin p) :
    (∑ j, (paths j).length) ≤ (d+1)*p*(paths i).length := by
  let S := pieceIncidences paths univ
  have equal : S.card = ∑ i, (paths i).length := pieceIncidences_card simple univ
  have active : S.Nonempty := card_pos.mp (equal.symm ▸ hn.trans_le dense)
  have bound (T : Finset (Fin p × Fin n)) (sub : T ⊆ S) :
      T.card^(d+1)*Fintype.card (Fin p) ≤ S.card^(d+1)*(T.image Prod.fst).card := by
    by_cases hit : T.Nonempty
    · obtain ⟨rows,ss,ok,mass⟩ := power_restrict_incidences paths simple allowed T sub
      have size : (T.image Prod.snd).card ≤ n := by simpa using card_le_univ (T.image Prod.snd)
      have h := record _ size _ (by simpa using card_le_univ (T.image Prod.fst))
        (card_pos.mpr (hit.image Prod.snd)) (card_pos.mpr (hit.image Prod.fst)) rows ss ok
      rw [mass,← equal] at h
      rw [Fintype.card_fin]
      apply Nat.le_of_mul_le_mul_left _ hn
      rw [mul_left_comm n,mul_left_comm n]
      exact h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ size))
    · simp [not_nonempty_iff_eq_empty.mp hit]
  have h := power_minimum_fiber active bound i
  rw [equal,Fintype.card_fin] at h
  simpa only [S,projectionFiberCard_row,List.toFinset_card_of_nodup (simple i)] using h

/-- Above the linear threshold the indexed maximizing input is itself
literal. The output can also be chosen distinct and nonempty. -/
theorem power_record_literal_cleaning (pos : 0 < d) (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (dense : n ≤ ∑ i, (paths i).length)
    (long : (d+1)*p < ∑ i, (paths i).length)
    (record : PowerBudgetRecord half k (d+1) n p (∑ i, (paths i).length)) :
    Function.Injective paths ∧ (∀ i, paths i ≠ []) ∧
    ∃ v ≤ n, ∃ q ≤ p, ∃ rows : Fin q → List (Fin v),
      Function.Injective rows ∧ (∀ i, rows i ≠ []) ∧
      (∀ i, (rows i).Nodup) ∧ localOrderAdmissible half k rows ∧
      (∑ i, (paths i).length) ≤ (18*(25600*(4*(2*4^d)^2)))*(∑ i, (rows i).length) ∧
      (∑ i, (rows i).length) ≤ (∑ i, (paths i).length) ∧ listOutputAverageCaps rows := by
  have lengths (i : Fin p) : 2 ≤ (paths i).length := by
    by_contra! h
    have low := power_record_row_floor hn paths simple allowed dense record i
    exact long.not_ge (low.trans ((Nat.mul_le_mul_left _ (show (paths i).length ≤ 1 by omega)).trans_eq
      (mul_one _)))
  have free : HalfBridgeFree (SourceAudit.BeforeIn paths) k := by
    cases half
    · exact (show BridgeFree (SourceAudit.BeforeIn paths) k from allowed).halfFree
    · exact allowed
  have dist := nontrivial_halfFree_paths_injective simple lengths two free
  have ne (i : Fin p) : paths i ≠ [] := fun h => by have := lengths i; simp [h] at this
  exact ⟨dist,ne,regularization_list_output_average_distinct_of_indexed_with_retention
    paths dist ne simple allowed two hn hp dense
    (fun h => power_record_cleaning pos hn hp paths simple allowed dense h record)⟩

/-- The selected maximum K beats every normalized competitor. Using
K ≤ v q cancels one power and leaves a bound independent of v and q. -/
theorem exists_large_power_record (half : Bool) (k d : ℕ) (hn : 0 < n) (hp : 0 < p) :
    ∃ v ≤ n, ∃ q ≤ p, 0 < v ∧ 0 < q ∧ ∃ paths : Fin q → List (Fin v),
      (∀ i, (paths i).Nodup) ∧ localOrderAdmissible half k paths ∧
      (∀ other : Fin q → List (Fin v), (∀ i, (other i).Nodup) →
        localOrderAdmissible half k other → (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      v ≤ ∑ i, (paths i).length ∧ q ≤ ∑ i, (paths i).length ∧
      PowerBudgetRecord half k (d+1) v q (∑ i, (paths i).length) ∧
      ∀ a ≤ n, ∀ b ≤ p, 0 < a → 0 < b → ∀ rows : Fin b → List (Fin a),
        (∀ i, (rows i).Nodup) → localOrderAdmissible half k rows →
        (∑ i, (rows i).length)^(d+1) ≤ (∑ i, (paths i).length)^d*(n*p) := by
  obtain ⟨v,hv,q,hq,pv,pq,paths,ss,legal,top,dense,long,record,best⟩ :=
    exists_power_budget_record half k (d+1) hn hp
  refine ⟨v,hv,q,hq,pv,pq,paths,ss,legal,top,dense,long,record,?_⟩
  intro a ha b hb pa pb rows simple ok
  let M := ∑ i, (paths i).length
  have room : M ≤ v*q := calc
    _ ≤ ∑ _i : Fin q, v := sum_le_sum fun i _ => by
      simpa only [List.toFinset_card_of_nodup (ss i),Fintype.card_fin] using card_le_univ (paths i).toFinset
    _ = _ := by simp [mul_comm]
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos pv pq)
  refine (best a ha b hb pa pb rows simple ok).trans ?_
  calc
    M^(d+1)*(a*b) ≤ (M^d*(v*q))*(n*p) := by
      rw [pow_succ]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ room) (Nat.mul_le_mul ha hb)
    _ = _ := by unfold M; ring

end OnlineReachabilityPreservers
