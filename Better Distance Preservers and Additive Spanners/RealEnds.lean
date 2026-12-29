import RealScales
namespace Better.Balls.Track
open Finset
variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {a b D e K F Q Z : ℕ}
    {I : Initial G H a b D e K F Q Z} {x y : V} {n : ℕ}
    {P : Ledger V} (t : Track I x y n) {q s : Piece V} {R : ℝ}

noncomputable def realEnd (rev : Bool) (R : ℝ) :=
  t.Q.filter (fun p => (I.massOf (t.beforeAt rev p):ℝ) < R)

theorem real_down (rev : Bool) (hs : s ∈ t.Q) (hq : q ∈ t.realEnd rev R)
    (lt : rankAt rev n s < rankAt rev n q) : s ∈ t.realEnd rev R := by
  exact mem_filter.mpr ⟨hs,lt_of_le_of_lt (Nat.cast_le.mpr
    (I.mass_mono (t.before_mono rev lt.le))) (mem_filter.mp hq).2⟩

theorem real_minimal (rev : Bool) {S : Finset (Piece V)}
    (sub : S ⊆ t.Q) (mass : R ≤ I.massOf S)
    (down : ∀ q ∈ S, ∀ s ∈ t.Q, rankAt rev n s < rankAt rev n q → s ∈ S) :
    t.realEnd rev R ⊆ S := by
  intro q h
  obtain ⟨hq,low⟩ := mem_filter.mp h
  by_contra miss
  apply (not_lt_of_ge (mass.trans (Nat.cast_le.mpr (I.mass_mono (T := t.beforeAt rev q) ?_)))) low
  intro s hs
  have sn := (t.legal s (sub hs)).nonempty
  have sb := (t.legal s (sub hs)).bound
  have qn := (t.legal q hq).nonempty
  have qb := (t.legal q hq).bound
  have ord := t.ord s (sub hs) q hq (by rintro rfl; contradiction)
  have nope := mt (down s hs q hq) miss
  exact mem_filter.mpr ⟨sub hs,by cases rev <;> simp [rankAt] at nope ⊢ <;> omega⟩

theorem real_mass (rev : Bool) (full : R ≤ I.massOf t.Q) :
    R ≤ I.massOf (t.realEnd rev R) := by
  classical
  by_cases all : t.Q ⊆ t.realEnd rev R
  · exact full.trans (Nat.cast_le.mpr (I.mass_mono all))
  obtain ⟨p,hp,hmin⟩ := exists_min_image (t.Q \ t.realEnd rev R) (rankAt rev n)
    (sdiff_nonempty.mpr all)
  obtain ⟨mem,miss⟩ := mem_sdiff.mp hp
  have hi : R ≤ I.massOf (t.beforeAt rev p) :=
    le_of_not_gt (fun l => miss (mem_filter.mpr ⟨mem,l⟩))
  apply hi.trans
  apply Nat.cast_le.mpr
  apply I.mass_mono
  intro s hs
  obtain ⟨hs,lt⟩ := mem_filter.mp hs
  by_contra out
  exact not_lt_of_ge (hmin s (mem_sdiff.mpr ⟨hs,out⟩)) lt

theorem real_sub (rev : Bool) (small : R ≤ ((b^3*Z:ℕ):ℝ)) :
    t.realEnd rev R ⊆ t.endSet rev := by
  intro s hs
  obtain ⟨mem,lo⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨mem,Nat.cast_lt.mp (lo.trans_le small)⟩

noncomputable def realArea [DecidableEq V] (rev : Bool) (R : ℝ) :=
  (t.realEnd rev R).biUnion I.area

theorem area_sub [DecidableEq V] (rev : Bool) (small : R ≤ ((b^3*Z:ℕ):ℝ)) :
    t.realArea rev R ⊆ (t.endSet rev).biUnion I.area := by
  intro v hv
  obtain ⟨s,hs,hv⟩ := mem_biUnion.mp hv
  exact mem_biUnion.mpr ⟨s,t.real_sub rev small hs,hv⟩

/-- The real prefix/suffix results at any threshold up to the internal
one, including the exact nonintegral threshold beta^(5/3) E. -/
theorem real_purchase [DecidableEq V] (small : R ≤ ((b^3*Z:ℕ):ℝ))
    (hb : 0 < b) (hz : 0 < Z) {T : ℕ} (room : allowance b D F ≤ T)
    (viol : ¬Price G H P x y (n+T)) :
    let L := t.realArea false R
    let U := t.realArea true R
    let A : ℕ := 8*F*b^3*multiplicity D+2*radiusCost b D
    (∀ rev, R ≤ I.massOf (t.realEnd rev R) ∧
      R ≤ ((t.realArea rev R).card:ℝ)*multiplicity D) ∧
    Disjoint (t.realEnd false R) (t.realEnd true R) ∧
    (∀ u ∈ L, ∀ v ∈ U, H.edist x u ≤ G.edist x u + A ∧ H.edist v y ≤ G.edist v y + A) ∧
    ∀ p ∈ t.Q, (Disjoint L (I.score P p.center) ∨ Disjoint U (I.score P p.center)) ∧
      L ∪ U ⊆ I.score (t.buy P) p.center := by
  have fail : ¬Price G H P x y (n+allowance b D F) :=
    fun h => viol (h.weaken (Nat.add_le_add_left room _))
  have lo := t.area_sub false small
  have hi := t.area_sub true small
  refine ⟨?_,(t.no_end_overlap hb hz fail).mono (t.real_sub _ small) (t.real_sub _ small),
    fun _ hu _ hv => t.printed_twenty_one hb hz (lo hu) (hi hv),?_⟩
  · intro rev
    have mass := t.real_mass rev (small.trans (Nat.cast_le.mpr (t.purchased_mass hb hz fail)))
    refine ⟨mass,mass.trans ?_⟩
    exact_mod_cast t.lemma_twenty hb (S := t.realEnd rev R) (filter_subset _ _)
  intro p hp
  exact ⟨(t.printed_twenty_two hb hz hp fail).imp (fun h => h.mono_left lo)
    (fun h => h.mono_left hi),Subset.trans (union_subset_union lo hi) (t.printed_twenty_three P hp)⟩
end Better.Balls.Track
