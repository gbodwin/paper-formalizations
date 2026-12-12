import OnlineReachabilityPreservers.PowerRecordBoxes

/-! Cleaning at a scale with superlinear growth along the diagonal. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
variable {n p N P k : ℕ} {half : Bool}

private theorem stripe_card {a b t : ℕ} (fit : a ≤ t*b) (pos : 0 < t)
    (S : Finset (Fin a)) (c : Fin t) (same : ∀ i ∈ S, i.val % t = c.val) :
    S.card ≤ b := by
  refine card_le_card_of_injOn (fun i => i.val / t) (t := range b) ?_ ?_ |>.trans (card_range b).le
  · intro i _
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul pos).mpr
      (i.isLt.trans_le (fit.trans_eq (mul_comm _ _))))
  · intro i hi j hj eq
    exact Fin.ext (by rw [← Nat.mod_add_div i.val t,← Nat.mod_add_div j.val t,
      same i hi,same j hj,show i.val / t = j.val / t from eq])

theorem scaled_rectangle_mass_bound {M a b : ℕ} (pa : 0 < a) (pb : 0 < b)
    (top : ∀ other : Fin p → List (Fin n), (∀ i, (other i).Nodup) →
      localOrderAdmissible half k other → (∑ i, (other i).length) ≤ M)
    (vertices : N ≤ a*n) (count : P ≤ b*p)
    (paths : Fin P → List (Fin N)) (simple : ∀ i, (paths i).Nodup)
    (ok : localOrderAdmissible half k paths) : (∑ i, (paths i).length) ≤ (b*a)*M := by
  let S := pieceIncidences paths univ
  let color (x : Fin P × Fin N) : Fin b × Fin a :=
    (⟨x.1.val % b,Nat.mod_lt _ pb⟩,⟨x.2.val % a,Nat.mod_lt _ pa⟩)
  have bound (c : Fin b × Fin a) : (S.filter fun x => color x = c).card ≤ M := by
    let T := S.filter fun x => color x = c
    have r : (T.image Prod.fst).card ≤ p := by
      apply stripe_card count pb _ c.1
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact congrArg (fun y => y.1.val) (show color x = c from (mem_filter.mp hx).2)
    have v : (T.image Prod.snd).card ≤ n := by
      apply stripe_card vertices pa _ c.2
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact congrArg (fun y => y.2.val) (show color x = c from (mem_filter.mp hx).2)
    obtain ⟨part,ss,legal,mass⟩ := power_restrict_incidences paths simple ok T (filter_subset _ _)
    obtain ⟨out,so,lo,total⟩ := exists_disjoint_copies_with_budgets (t := 1) part ss legal
      (by simpa using v : 1*(T.image Prod.snd).card ≤ n) (by simpa using r : 1*(T.image Prod.fst).card ≤ p)
    rw [one_mul,mass] at total
    exact total.symm.trans_le (top out so lo)
  calc
    _ = S.card := (pieceIncidences_card simple univ).symm
    _ = ∑ c, (S.filter fun x => color x = c).card :=
      card_eq_sum_card_fiberwise (fun x _ => mem_univ (color x))
    _ ≤ ∑ _c : Fin b × Fin a, M := sum_le_sum fun c _ => bound c
    _ = _ := by simp [sum_const,smul_eq_mul]

variable {E A B : Type*} [DecidableEq A] [DecidableEq B]
variable {S : Finset E} {f : E → A} {g : E → B} {C : ℕ}

private theorem stripe_tail
    (small : ∀ R ⊆ S, C*(R.image f).card ≤ (S.image f).card → 4*R.card ≤ S.card) :
    ∃ R ⊆ S, 4*R.card ≤ S.card ∧
      ∀ x ∈ S, x ∉ R → (S.image f).card * projectionFiberCard S f (f x) ≤ C*S.card := by
  classical
  let N := (S.image f).card
  let R := S.filter fun x => C*S.card < N * projectionFiberCard S f (f x)
  have sub : R ⊆ S := filter_subset _ _
  refine ⟨R,sub,?_,fun x on off => le_of_not_gt fun h => off (mem_filter.mpr ⟨on,h⟩)⟩
  by_cases hit : R.Nonempty
  · have hs : 0 < S.card := card_pos.mpr (hit.mono sub)
    have hits : (S.filter fun x => f x ∈ R.image f) = R := by
      ext x
      constructor
      · intro h
        obtain ⟨on,eq⟩ := mem_filter.mp h
        obtain ⟨y,hy,same⟩ := mem_image.mp eq
        exact mem_filter.mpr ⟨on,same ▸ (mem_filter.mp hy).2⟩
      · exact fun h => mem_filter.mpr ⟨sub h,mem_image_of_mem f h⟩
    have weigh : (R.image f).card * (C*S.card) ≤ N * R.card := calc
      _ = ∑ _y ∈ R.image f, C*S.card := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ y ∈ R.image f, N * projectionFiberCard S f y := by
        apply sum_le_sum
        intro y hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        exact (mem_filter.mp hx).2.le
      _ = _ := by
        rw [← mul_sum]
        unfold projectionFiberCard
        rw [sum_card_fiberwise_eq_card_filter,hits]
    apply small R sub
    apply Nat.le_of_mul_le_mul_right _ hs
    rw [mul_assoc,mul_left_comm]
    exact weigh.trans (Nat.mul_le_mul_left _ (card_le_card sub))
  · simp [not_nonempty_iff_eq_empty.mp hit]

private theorem weak_of_stripe {R T : Finset E} {C : ℕ}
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

private theorem stripe_uniform_extraction (active : S.Nonempty)
    (first : ∀ R ⊆ S, C*(R.image f).card ≤ (S.image f).card → 4*R.card ≤ S.card)
    (second : ∀ R ⊆ S, C*(R.image g).card ≤ (S.image g).card → 4*R.card ≤ S.card) :
    ∃ T ⊆ S, S.card ≤ (4*(2*C)^2)*T.card ∧
      ProjectionWeakUniform T f 64 ∧ ProjectionWeakUniform T g 64 := by
  classical
  obtain ⟨R,rsub,rcap,rt⟩ := stripe_tail first
  obtain ⟨V,vsub,vcap,vt⟩ := stripe_tail second
  let T := S \ (R ∪ V)
  have sub : T ⊆ S := sdiff_subset
  have mass : S.card ≤ 2*T.card := by
    have eq : T.card+(R ∪ V).card = S.card := card_sdiff_add_card_eq_card (union_subset rsub vsub)
    have := card_union_le R V
    omega
  have rf := weak_of_stripe sub mass (fun _ h r => (mem_sdiff.mp h).2 (mem_union_left _ r)) rt
  have rg := weak_of_stripe sub mass (fun _ h v => (mem_sdiff.mp h).2 (mem_union_right _ v)) vt

  have rp : T.Nonempty := card_pos.mp (by have := card_pos.mpr active; omega)
  obtain ⟨U,inside,cubic,uf,ug⟩ := weak_uniform_cubic_refinement rp rf rg
  obtain ⟨T,tu,half,tf,tg⟩ := two_power_tail_trim (d := 2) (by decide) uf ug
  refine ⟨T,tu.trans (inside.trans sub),?_,fun y => (tf y).trans
    (Nat.mul_le_mul_right _ (by decide)),fun y => (tg y).trans (Nat.mul_le_mul_right _ (by decide))⟩
  calc
    _ ≤ 2*((2*C)^2*(2*T.card)) := mass.trans (Nat.mul_le_mul_left _
      (cubic.trans (Nat.mul_le_mul_left _ half)))
    _ = _ := by ring


/-- Growth by at least 4C under a simultaneous C-fold increase
in both budgets gives small tails on both sides at the larger scale. -/
theorem simultaneous_growth_extraction {B : ℕ} (pos : 0 < C)
    (vn : N = C*n) (rp : P = C*p)
    (top : ∀ other : Fin p → List (Fin n), (∀ i, (other i).Nodup) →
      localOrderAdmissible half k other → (∑ i, (other i).length) ≤ B)
    (paths : Fin P → List (Fin N)) (simple : ∀ i, (paths i).Nodup)
    (ok : localOrderAdmissible half k paths)
    (active : (pieceIncidences paths univ).Nonempty)
    (gain : 4*(C*B) ≤ ∑ i, (paths i).length) :
    let S := pieceIncidences paths univ
    ∃ T ⊆ S, S.card ≤ (4*(2*C)^2)*T.card ∧
      ProjectionWeakUniform T Prod.fst 64 ∧ ProjectionWeakUniform T Prod.snd 64 := by
  intro S
  rw [← pieceIncidences_card simple univ] at gain
  apply stripe_uniform_extraction active
  · intro R sub few
    have fit := few.trans (by simpa using card_le_univ (S.image Prod.fst) :
      (S.image Prod.fst).card ≤ P)
    have fit := fit.trans_eq rp
    obtain ⟨rows,ss,legal,mass⟩ := power_restrict_incidences paths simple ok R sub
    have bound := scaled_rectangle_mass_bound pos (by decide : 0 < 1) top
      (by rw [← vn]; simpa using card_le_univ (R.image Prod.snd))
      (by rw [one_mul]; exact Nat.le_of_mul_le_mul_left fit pos) rows ss legal
    rw [mass,one_mul] at bound
    exact (Nat.mul_le_mul_left 4 bound).trans gain
  · intro R sub few
    have fit := few.trans (by simpa using card_le_univ (S.image Prod.snd) :
      (S.image Prod.snd).card ≤ N)
    have fit := fit.trans_eq vn
    obtain ⟨rows,ss,legal,mass⟩ := power_restrict_incidences paths simple ok R sub
    have bound := scaled_rectangle_mass_bound (by decide : 0 < 1) pos top
      (by rw [one_mul]; exact Nat.le_of_mul_le_mul_left fit pos)
      (by rw [← rp]; simpa using card_le_univ (R.image Prod.fst)) rows ss legal
    rw [mass,mul_one] at bound
    exact (Nat.mul_le_mul_left 4 bound).trans gain

set_option maxHeartbeats 800000 in
/-- Under simultaneous growth, the factor-four output-average conclusion
has a loss depending only on the scale factor, at every cutoff. -/
theorem simultaneous_growth_cleaning {a b B : ℕ} (pos : 0 < C)
    (vn : n = C*a) (rp : p = C*b)
    (top : ∀ other : Fin b → List (Fin a), (∀ i, (other i).Nodup) →
      localOrderAdmissible half k other → (∑ i, (other i).length) ≤ B)
    (hn : 0 < n) (hp : 0 < p)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (gain : 4*(C*B) ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ rows : Fin q → List (Fin v),
      (∀ i, (rows i).Nodup) ∧ localOrderAdmissible half k rows ∧
      M ≤ (25600*(4*(2*C)^2))*(∑ i, (rows i).length) ∧
      (∑ i, (rows i).length) ≤ M ∧ listOutputAverageCaps rows := by
  intro M
  let S := pieceIncidences paths univ
  let D := 4*(2*C)^2
  have equal : S.card = M := pieceIncidences_card simple univ
  have active : S.Nonempty := card_pos.mp (equal.symm ▸ hn.trans_le dense)
  obtain ⟨T,sub,retain,rows,vertices⟩ := simultaneous_growth_extraction pos vn rp top paths simple allowed active gain
  have mass : M ≤ D*T.card := equal.symm.trans_le retain
  have hit : T.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (lt_of_lt_of_le (hn.trans_le dense) mass))
  by_cases low : M ≤ (25600*D)*max n p
  · exact regularization_list_output_average_of_linear_mass_with_factor half hn hp dense long low
  have large {X : Type} [DecidableEq X] (f : Fin p × Fin n → X) (size : (T.image f).card ≤ max n p) :
      25600 ≤ (T.card:ℝ)/(T.image f).card := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr (hit.image f)))).mpr
    have claim : 25600*(T.image f).card ≤ T.card := by
      by_contra! small
      apply low
      calc
        _ ≤ D*T.card := mass
        _ ≤ D*(25600*max n p) := Nat.mul_le_mul_left _ (small.le.trans (Nat.mul_le_mul_left _ size))
        _ = _ := by ring
    exact_mod_cast claim
  obtain ⟨v,hv,q,hq,out,ok,free,keep,under,caps⟩ :=
    exists_output_caps_from_weak_incidence_region half paths simple allowed T sub hit
      (by unfold D; positivity : 0 < D) mass ((card_le_card sub).trans_eq equal) rows vertices
      (large Prod.fst ((by simpa using card_le_univ (T.image Prod.fst) : (T.image Prod.fst).card ≤ p).trans
        (le_max_right _ _)))
      (large Prod.snd ((by simpa using card_le_univ (T.image Prod.snd) : (T.image Prod.snd).card ≤ n).trans
        (le_max_left _ _)))
  exact ⟨v,hv,q,hq,out,ok,free,keep.trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right D (by decide : 1024 ≤ 25600))),under,caps⟩

end OnlineReachabilityPreservers
