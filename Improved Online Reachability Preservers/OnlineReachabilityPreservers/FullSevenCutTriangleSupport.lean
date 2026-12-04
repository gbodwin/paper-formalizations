import OnlineReachabilityPreservers.FullContiguousWalkNormalForms
import OnlineReachabilityPreservers.FullSevenRealizedContactPhases

/-! The two support roles of triangles on a closing row give a graph
with a leaf in every nonempty edge subset. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

variable {I V : Type*} [DecidableEq V] {paths : I → List V}

private theorem noCompetingWalk {k l : ℕ} (short : NoShortOtherRowWalk paths k)
    {river : I} {v : Fin (l + 1) → V} {a : Fin l → I} (small : l + 1 ≤ k)
    (r : Before paths river (v 0) (v (Fin.last l)))
    (outside : ∀ i, a i ≠ river)
    (step : ∀ i, Before paths (a i) (v i.castSucc) (v i.succ)) : False := by
  have w : OtherRowWalk paths river (v 0) (v (Fin.last l)) l := {
    vertex := fun j => v ⟨j % (l + 1), Nat.mod_lt _ (by omega)⟩
    row := fun j => if h : j < l then a ⟨j, h⟩ else river
    first := by simp
    last := by simp [Nat.mod_eq_of_lt (Nat.lt_succ_self l), Fin.last]
    step := by
      intro j hj
      simpa [hj, Nat.mod_eq_of_lt (show j < l + 1 by omega),
        Nat.mod_eq_of_lt (show j+1 < l+1 by omega)] using
        And.intro (outside ⟨j, hj⟩) (step ⟨j, hj⟩)
  }
  exact (short small r).false w

/-- Two smaller corners at the ends of a support edge give a competing
four-step walk. The cross-cut river comparison is used in the middle. -/
theorem cut_triangle_not_earlier_on_both_legs (short : NoShortOtherRowWalk paths 5)
    {h a b a' b' : I} {x' y' z zA zB : V}
    (hA : h ≠ a) (bA : b ≠ a) (a'A : a' ≠ a) (b'A : b' ≠ a)
    (enter : Before paths b' zA x') (cross : Before paths h x' y')
    (exit : Before paths a' y' zB) (onB : Before paths b zB z) :
    ¬ Before paths a zA z := by
  intro onA
  refine noCompetingWalk (v := ![zA, x', y', zB, z]) (a := ![b', h, a', b]) short (by decide) onA ?_ ?_
  · intro i
    fin_cases i <;> assumption
  · intro i
    fin_cases i <;> assumption

/-- The reversed corner order gives the same obstruction, now with
the second supporting row as the river. -/
theorem cut_triangle_not_later_on_both_legs (short : NoShortOtherRowWalk paths 5)
    {h a b a' b' : I} {x' y' z zA zB : V}
    (hB : h ≠ b) (aB : a ≠ b) (a'B : a' ≠ b) (b'B : b' ≠ b)
    (enter : Before paths b' zA x') (cross : Before paths h x' y')
    (exit : Before paths a' y' zB) (onA : Before paths a z zA) :
    ¬ Before paths b z zB := by
  intro onB
  refine noCompetingWalk (v := ![z, zA, x', y', zB]) (a := ![a, b', h, a']) short (by decide) onB ?_ ?_
  · intro i
    fin_cases i <;> assumption
  · intro i
    fin_cases i <;> assumption

/-- Two corners on a first leg follow the order of their contacts on
the closing row. A weak reversal supplies a shortcut for one second leg. -/
theorem cut_triangle_first_leg_corner_before_contact
    (short : NoShortOtherRowWalk paths 4) {h a b b' : I} {z z' x x' : V}
    (aB : a ≠ b) (b'B : b' ≠ b) (hB : h ≠ b)
    (onH : x ∈ paths h) (onH' : x' ∈ paths h)
    (firstLeg : Before paths a z z') (second : Before paths b z x)
    (second' : Before paths b' z' x') : Before paths h x x' := by
  by_cases same : x = x'
  · subst x'
    exact (noCompetingWalk (v := ![z, z', x]) (a := ![a, b']) short (by decide) second
      (by intro i; fin_cases i <;> assumption) (by intro i; fin_cases i <;> assumption)).elim
  rcases listBefore_total onH onH' same with forward | reverse
  · exact forward
  · exact (noCompetingWalk (v := ![z, z', x', x]) (a := ![a, b', h]) short (by decide) second
      (by intro i; fin_cases i <;> assumption) (by intro i; fin_cases i <;> assumption)).elim

/-- Two corners on a second leg also follow the order of their
contacts on the closing row. -/
theorem cut_triangle_second_leg_corner_before_contact
    (short : NoShortOtherRowWalk paths 4) {h a a' b : I} {y y' z z' : V}
    (aA' : a ≠ a') (bA' : b ≠ a') (hA' : h ≠ a')
    (onH : y ∈ paths h) (onH' : y' ∈ paths h)
    (secondLeg : Before paths b z z') (first : Before paths a y z)
    (first' : Before paths a' y' z') : Before paths h y y' := by
  by_cases same : y = y'
  · subst y'
    exact (noCompetingWalk (v := ![y, z, z']) (a := ![a, b]) short (by decide) first'
      (by intro i; fin_cases i <;> assumption) (by intro i; fin_cases i <;> assumption)).elim
  rcases listBefore_total onH onH' same with forward | reverse
  · exact forward
  · exact (noCompetingWalk (v := ![y', y, z, z']) (a := ![h, a, b]) short (by decide) first'
      (by intro i; fin_cases i <;> assumption) (by intro i; fin_cases i <;> assumption)).elim

/-- A family of directed triangles whose closing comparisons all
cross the same boundary of a fixed row. An edge records its first
and second supporting rows. -/
structure CutTriangleSupport (paths : I → List V) (h : I)
    (earlier later : I → V) (corner : I → I → V) (edges : Finset (I × I)) : Prop where
  different : ∀ ⦃a b⦄, (a, b) ∈ edges → h ≠ a ∧ h ≠ b ∧ a ≠ b
  crossed : ∀ ⦃a b a' b'⦄, (a, b) ∈ edges → (a', b') ∈ edges → Before paths h (earlier b) (later a')
  firstStep : ∀ ⦃a b⦄, (a, b) ∈ edges → Before paths a (later a) (corner a b)
  secondStep : ∀ ⦃a b⦄, (a, b) ∈ edges → Before paths b (corner a b) (earlier b)

variable {h : I} {earlier later : I → V} {corner : I → I → V} {edges : Finset (I × I)}

/-- Support rows are tagged by their roles in the two coordinates of
an edge. A closing row may meet both roles at the same label. -/
structure TriangleSupport (paths : I → List V) (h : I)
    (earlier later : I → V) (corner : I → I → V) (edges : Finset (I × I)) : Prop where
  different : ∀ ⦃a b⦄, (a, b) ∈ edges → h ≠ a ∧ h ≠ b ∧ a ≠ b
  closes : ∀ ⦃a b⦄, (a, b) ∈ edges → Before paths h (earlier b) (later a)
  firstStep : ∀ ⦃a b⦄, (a, b) ∈ edges → Before paths a (later a) (corner a b)
  secondStep : ∀ ⦃a b⦄, (a, b) ∈ edges → Before paths b (corner a b) (earlier b)

theorem CutTriangleSupport.toTriangleSupport
    (s : CutTriangleSupport paths h earlier later corner edges) :
    TriangleSupport paths h earlier later corner edges := by
  constructor
  · exact s.different
  · intro a b on
    exact s.crossed on on
  · exact s.firstStep
  · exact s.secondStep

private theorem shortFour_of_shortFive (short : NoShortOtherRowWalk paths 5) :
    NoShortOtherRowWalk paths 4 := by
  intro i x y l bound step
  exact short (by omega) step

private theorem before_trans_at_row {i : I} {u v w : V}
    (first : Before paths i u v) (second : Before paths i v w) : Before paths i u w :=
  ⟨first.1, second.2.1, first.2.2.trans second.2.2⟩

private theorem TriangleSupport.first_corners_ne
    (s : TriangleSupport paths h earlier later corner edges)
    (unique : ∀ ⦃i j u v⦄, i ≠ j → u ∈ paths i → u ∈ paths j →
      v ∈ paths i → v ∈ paths j → u = v)
    (short : NoShortOtherRowWalk paths 5)
    {a b b' : I} (one : (a, b) ∈ edges) (two : (a, b') ∈ edges) (distinct : b ≠ b') :
    corner a b ≠ corner a b' := by
  intro same
  have step := s.secondStep one
  have step' : Before paths b' (corner a b) (earlier b') := same ▸ s.secondStep two
  by_cases equal : earlier b = earlier b'
  · have vertices := unique distinct step.1 step'.1 step.2.1 (equal ▸ step'.2.1)
    exact listBefore_ne step vertices
  rcases listBefore_total (s.closes one).1 (s.closes two).1 equal with order | order
  · exact noCompetingWalk (v := ![corner a b, earlier b, earlier b']) (a := ![b, h]) short
      (by decide) step' (by intro i; fin_cases i; exact distinct; exact (s.different two).2.1)
      (by intro i; fin_cases i <;> assumption)
  · exact noCompetingWalk (v := ![corner a b, earlier b', earlier b]) (a := ![b', h]) short
      (by decide) step (by intro i; fin_cases i; exact distinct.symm; exact (s.different one).2.1)
      (by intro i; fin_cases i <;> assumption)

private theorem TriangleSupport.second_corners_ne
    (s : TriangleSupport paths h earlier later corner edges)
    (unique : ∀ ⦃i j u v⦄, i ≠ j → u ∈ paths i → u ∈ paths j →
      v ∈ paths i → v ∈ paths j → u = v)
    (short : NoShortOtherRowWalk paths 5)
    {a a' b : I} (one : (a, b) ∈ edges) (two : (a', b) ∈ edges) (distinct : a ≠ a') :
    corner a b ≠ corner a' b := by
  intro same
  have step := s.firstStep one
  have step' : Before paths a' (later a') (corner a b) := same ▸ s.firstStep two
  by_cases equal : later a = later a'
  · have vertices := unique distinct step.1 (equal ▸ step'.1) step.2.1 step'.2.1
    exact listBefore_ne step vertices
  rcases listBefore_total (s.closes one).2.1 (s.closes two).2.1 equal with order | order
  · exact noCompetingWalk (v := ![later a, later a', corner a b]) (a := ![h, a']) short
      (by decide) step (by intro i; fin_cases i; exact (s.different one).1; exact distinct.symm)
      (by intro i; fin_cases i <;> assumption)
  · exact noCompetingWalk (v := ![later a', later a, corner a b]) (a := ![h, a]) short
      (by decide) step' (by intro i; fin_cases i; exact (s.different two).1; exact distinct)
      (by intro i; fin_cases i <;> assumption)

/-- An interior corner on the first leg can meet only a second leg
with one support edge. -/
theorem TriangleSupport.middle_first_corner_forces_second_leaf
    (s : TriangleSupport paths h earlier later corner edges)
    (unique : ∀ ⦃i j u v⦄, i ≠ j → u ∈ paths i → u ∈ paths j →
      v ∈ paths i → v ∈ paths j → u = v)
    (free : BridgeFree (Before paths) 5)
    {a b lo hi : I} (on : (a, b) ∈ edges) (lower : (a, lo) ∈ edges) (upper : (a, hi) ∈ edges)
    (before : Before paths a (corner a lo) (corner a b))
    (after : Before paths a (corner a b) (corner a hi)) :
    ∀ a', (a', b) ∈ edges → a' = a := by
  intro a' on'
  by_contra separate
  let short := noShortOtherRowWalk_of_fullFree_unique_le_six paths (@unique) free (by decide)
  have different := s.second_corners_ne (@unique) short on on' (Ne.symm separate)
  rcases listBefore_total (s.secondStep on).1 (s.secondStep on').1 different with later | earlier
  · have hiOff : hi ≠ b := fun same => listBefore_ne after (by rw [same])
    have forward := cut_triangle_second_leg_corner_before_contact (shortFour_of_shortFive short)
      (Ne.symm separate) (s.different on').2.2.symm (s.different on').1 (s.closes on).2.1
      (s.closes on').2.1 later (s.firstStep on) (s.firstStep on')
    exact cut_triangle_not_later_on_both_legs short (s.different on).2.1 (s.different on).2.2
      (s.different on').2.2 hiOff (s.secondStep upper)
      (before_trans_at_row (s.closes upper) forward) (s.firstStep on') after later
  · have loOff : lo ≠ b := fun same => listBefore_ne before (by rw [same])
    have forward := cut_triangle_first_leg_corner_before_contact (shortFour_of_shortFive short)
      (s.different lower).2.2 loOff.symm (s.different lower).2.1 (s.closes lower).1
      (s.closes on).1 before (s.secondStep lower) (s.secondStep on)
    exact cut_triangle_not_earlier_on_both_legs short (s.different on).1 (s.different on).2.2.symm
      separate (s.different lower).2.2.symm (s.secondStep lower)
      (before_trans_at_row forward (s.closes on')) (s.firstStep on') earlier before

/-- An interior corner on the second leg can meet only a first leg
with one support edge. -/
theorem TriangleSupport.middle_second_corner_forces_first_leaf
    (s : TriangleSupport paths h earlier later corner edges)
    (unique : ∀ ⦃i j u v⦄, i ≠ j → u ∈ paths i → u ∈ paths j →
      v ∈ paths i → v ∈ paths j → u = v)
    (free : BridgeFree (Before paths) 5)
    {a b lo hi : I} (on : (a, b) ∈ edges) (lower : (lo, b) ∈ edges) (upper : (hi, b) ∈ edges)
    (before : Before paths b (corner lo b) (corner a b))
    (after : Before paths b (corner a b) (corner hi b)) :
    ∀ b', (a, b') ∈ edges → b' = b := by
  intro b' on'
  by_contra separate
  let short := noShortOtherRowWalk_of_fullFree_unique_le_six paths (@unique) free (by decide)
  have different := s.first_corners_ne (@unique) short on on' (Ne.symm separate)
  rcases listBefore_total (s.firstStep on).2.1 (s.firstStep on').2.1 different with later | earlier
  · have hiOff : hi ≠ a := fun same => listBefore_ne after (by rw [same])
    have forward := cut_triangle_second_leg_corner_before_contact (shortFour_of_shortFive short)
      hiOff.symm (s.different upper).2.2.symm (s.different upper).1
      (s.closes on).2.1 (s.closes upper).2.1 after (s.firstStep on) (s.firstStep upper)
    exact cut_triangle_not_later_on_both_legs short (s.different on).2.1 (s.different on).2.2
      (s.different upper).2.2 separate (s.secondStep on')
      (before_trans_at_row (s.closes on') forward) (s.firstStep upper) later after
  · have loOff : lo ≠ a := fun same => listBefore_ne before (by rw [same])
    have forward := cut_triangle_first_leg_corner_before_contact (shortFour_of_shortFive short)
      (s.different on').2.2 (Ne.symm separate) (s.different on').2.1 (s.closes on').1
      (s.closes on).1 earlier (s.secondStep on') (s.secondStep on)
    exact cut_triangle_not_earlier_on_both_legs short (s.different on).1 (s.different on).2.2.symm
      loOff (s.different on').2.2.symm (s.secondStep on')
      (before_trans_at_row forward (s.closes lower)) (s.firstStep lower) before earlier

/-- Every nonempty family of triangles on one closing row has a
support role of degree one. The closing comparisons may overlap,
nest or be disjoint. -/
theorem TriangleSupport.exists_leaf
    (s : TriangleSupport paths h earlier later corner edges)
    (unique : ∀ ⦃i j u v⦄, i ≠ j → u ∈ paths i → u ∈ paths j →
      v ∈ paths i → v ∈ paths j → u = v)
    (free : BridgeFree (Before paths) 5) (nonempty : edges.Nonempty) :
    ∃ a b, (a, b) ∈ edges ∧
      ((∀ b', (a, b') ∈ edges → b' = b) ∨ (∀ a', (a', b) ∈ edges → a' = a)) := by
  classical
  let short := noShortOtherRowWalk_of_fullFree_unique_le_six paths (@unique) free (by decide)
  let shortFour := shortFour_of_shortFive short
  obtain ⟨⟨a₀, b⟩, firstEdge, earliest⟩ :=
    exists_min_image edges (fun e => (paths h).idxOf (earlier e.2)) nonempty
  obtain ⟨⟨a, b₀⟩, atB, least⟩ := exists_min_image (edges.filter (fun e => e.2 = b))
    (fun e => (paths h).idxOf (later e.1)) ⟨(a₀, b), mem_filter.mpr ⟨firstEdge, rfl⟩⟩
  obtain ⟨on, eq⟩ := mem_filter.mp atB
  dsimp only at eq
  subst b₀
  refine ⟨a, b, on, ?_⟩
  by_cases leaf : ∀ a', (a', b) ∈ edges → a' = a
  · exact Or.inr leaf
  push Not at leaf
  obtain ⟨a', sideB, differentA⟩ := leaf
  apply Or.inl
  by_contra! other
  obtain ⟨b', sideA, differentB⟩ := other
  have onA : Before paths a (corner a b) (corner a b') := by
    rcases listBefore_total (s.firstStep on).2.1 (s.firstStep sideA).2.1
      (s.first_corners_ne (@unique) short on sideA differentB.symm) with natural | backwards
    · exact natural
    · have order := cut_triangle_first_leg_corner_before_contact shortFour (s.different sideA).2.2
        differentB.symm (s.different sideA).2.1 (s.closes sideA).1 (s.closes on).1
        backwards (s.secondStep sideA) (s.secondStep on)
      exact (order.2.2.not_ge (earliest (a, b') sideA)).elim
  have onB : Before paths b (corner a b) (corner a' b) := by
    rcases listBefore_total (s.secondStep on).1 (s.secondStep sideB).1
      (s.second_corners_ne (@unique) short on sideB differentA.symm) with natural | backwards
    · exact natural
    · have order := cut_triangle_second_leg_corner_before_contact shortFour differentA
        (s.different on).2.2.symm (s.different on).1
        (s.closes sideB).2.1 (s.closes on).2.1 backwards
        (s.firstStep sideB) (s.firstStep on)
      exact (order.2.2.not_ge (least (a', b) (mem_filter.mpr ⟨sideB, rfl⟩))).elim
  have earlierY := cut_triangle_second_leg_corner_before_contact shortFour differentA.symm
    (s.different sideB).2.2.symm (s.different sideB).1 (s.closes on).2.1
    (s.closes sideB).2.1 onB (s.firstStep on) (s.firstStep sideB)
  exact cut_triangle_not_later_on_both_legs short (s.different on).2.1 (s.different on).2.2
    (s.different sideB).2.2 differentB (s.secondStep sideA)
    (before_trans_at_row (s.closes sideA) earlierY) (s.firstStep sideB) onA onB

theorem CutTriangleSupport.middle_first_corner_forces_second_leaf
    (s : CutTriangleSupport paths h earlier later corner edges)
    (unique : ∀ ⦃i j u v⦄, i ≠ j → u ∈ paths i → u ∈ paths j →
      v ∈ paths i → v ∈ paths j → u = v)
    (free : BridgeFree (Before paths) 5)
    {a b lo hi : I} (on : (a, b) ∈ edges) (lower : (a, lo) ∈ edges) (upper : (a, hi) ∈ edges)
    (before : Before paths a (corner a lo) (corner a b))
    (after : Before paths a (corner a b) (corner a hi)) :
    ∀ a', (a', b) ∈ edges → a' = a :=
  s.toTriangleSupport.middle_first_corner_forces_second_leaf (@unique) free on lower upper before after

theorem CutTriangleSupport.middle_second_corner_forces_first_leaf
    (s : CutTriangleSupport paths h earlier later corner edges)
    (unique : ∀ ⦃i j u v⦄, i ≠ j → u ∈ paths i → u ∈ paths j →
      v ∈ paths i → v ∈ paths j → u = v)
    (free : BridgeFree (Before paths) 5)
    {a b lo hi : I} (on : (a, b) ∈ edges) (lower : (lo, b) ∈ edges) (upper : (hi, b) ∈ edges)
    (before : Before paths b (corner lo b) (corner a b))
    (after : Before paths b (corner a b) (corner hi b)) :
    ∀ b', (a, b') ∈ edges → b' = b :=
  s.toTriangleSupport.middle_second_corner_forces_first_leaf (@unique) free on lower upper before after

theorem CutTriangleSupport.exists_leaf
    (s : CutTriangleSupport paths h earlier later corner edges)
    (unique : ∀ ⦃i j u v⦄, i ≠ j → u ∈ paths i → u ∈ paths j →
      v ∈ paths i → v ∈ paths j → u = v)
    (free : BridgeFree (Before paths) 5) (nonempty : edges.Nonempty) :
    ∃ a b, (a, b) ∈ edges ∧
      ((∀ b', (a, b') ∈ edges → b' = b) ∨ (∀ a', (a', b) ∈ edges → a' = a)) :=
  s.toTriangleSupport.exists_leaf (@unique) free nonempty

/-- Keeping a subset of the support edges preserves the cut conditions. -/
theorem CutTriangleSupport.mono
    (s : CutTriangleSupport paths h earlier later corner edges)
    {kept : Finset (I × I)} (inside : kept ⊆ edges) :
    CutTriangleSupport paths h earlier later corner kept := by
  constructor
  · intro a b on
    exact s.different (inside on)
  · intro a b a' b' one two
    exact s.crossed (inside one) (inside two)
  · intro a b on
    exact s.firstStep (inside on)
  · intro a b on
    exact s.secondStep (inside on)

/-- Keeping fewer edges preserves the tagged support conditions. -/
theorem TriangleSupport.mono
    (s : TriangleSupport paths h earlier later corner edges)
    {kept : Finset (I × I)} (inside : kept ⊆ edges) :
    TriangleSupport paths h earlier later corner kept := by
  constructor
  · intro a b on
    exact s.different (inside on)
  · intro a b on
    exact s.closes (inside on)
  · intro a b on
    exact s.firstStep (inside on)
  · intro a b on
    exact s.secondStep (inside on)

/-- A nonempty family has fewer edges than occupied support roles.
A row in both roles is counted once for each role. -/
theorem TriangleSupport.card_lt_support_roles [DecidableEq I]
    (s : TriangleSupport paths h earlier later corner edges)
    (unique : ∀ ⦃i j u v⦄, i ≠ j → u ∈ paths i → u ∈ paths j →
      v ∈ paths i → v ∈ paths j → u = v)
    (free : BridgeFree (Before paths) 5) (nonempty : edges.Nonempty) :
    edges.card < (edges.image Prod.fst).card + (edges.image Prod.snd).card := by
  classical
  induction edges using Finset.strongInduction with
  | H edges ih =>
    obtain ⟨a, b, on, leaf⟩ := s.exists_leaf (@unique) free nonempty
    let rest := edges.erase (a, b)
    have inside : rest ⊆ edges := erase_subset _ _
    have drop : rest.card + 1 = edges.card := card_erase_add_one on
    by_cases more : rest.Nonempty
    · have smaller : rest ⊂ edges := lt_of_le_of_ne inside (fun same => (mem_erase.mp (same ▸ on)).1 rfl)
      have restBound := ih rest smaller (s.mono inside) more
      have firstSubset : rest.image Prod.fst ⊆ edges.image Prod.fst := image_subset_image inside
      have secondSubset : rest.image Prod.snd ⊆ edges.image Prod.snd := image_subset_image inside
      rcases leaf with firstLeaf | secondLeaf
      · have firstStrict : (rest.image Prod.fst).card < (edges.image Prod.fst).card := by
          apply card_lt_card (lt_of_le_of_ne firstSubset ?_)
          intro same
          have used : a ∈ rest.image Prod.fst := same ▸ mem_image_of_mem Prod.fst on
          obtain ⟨⟨u, v⟩, remaining, eq⟩ := mem_image.mp used
          dsimp only at eq
          subst u
          have vEq := firstLeaf v (inside remaining)
          exact (mem_erase.mp remaining).1 (by rw [vEq])
        have other := card_le_card secondSubset
        omega
      · have secondStrict : (rest.image Prod.snd).card < (edges.image Prod.snd).card := by
          apply card_lt_card (lt_of_le_of_ne secondSubset ?_)
          intro same
          have used : b ∈ rest.image Prod.snd := same ▸ mem_image_of_mem Prod.snd on
          obtain ⟨⟨u, v⟩, remaining, eq⟩ := mem_image.mp used
          dsimp only at eq
          subst v
          have uEq := secondLeaf u (inside remaining)
          exact (mem_erase.mp remaining).1 (by rw [uEq])
        have other := card_le_card firstSubset
        omega
    · have zero : rest.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp more)
      have firstPos : 0 < (edges.image Prod.fst).card := card_pos.mpr ⟨a, mem_image_of_mem Prod.fst on⟩
      have secondPos : 0 < (edges.image Prod.snd).card := card_pos.mpr ⟨b, mem_image_of_mem Prod.snd on⟩
      omega

/-- Record all triangles on a fixed closing row as edges between
their two supporting roles. -/
theorem exists_triangleSupport_of_patterns [LinearOrder I] [Fintype I] [Fintype V]
    (paths : I → List V) (h : I) (initial : Finset (I × V))
    (patterns : Finset (TriangleShiftPattern I V)) (nonempty : patterns.Nonempty)
    (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j u v⦄, i ≠ j → u ∈ paths i → u ∈ paths j →
      v ∈ paths i → v ∈ paths j → u = v)
    (kept : patterns ⊆ survivingTriangleShiftPatterns paths initial)
    (closes : ∀ t ∈ patterns, t.closing = h) :
    ∃ earlier later corner, TriangleSupport paths h earlier later corner
        (patterns.image fun t => (t.first, t.second)) ∧
      ∀ t ∈ patterns, earlier t.second = t.x ∧ later t.first = t.y ∧ corner t.first t.second = t.z := by
  classical
  obtain ⟨t₀, _⟩ := nonempty
  let contact (i j : I) : V :=
    ((pairClosingContact paths (i, j)).map Prod.snd).getD t₀.x
  have shared {i j : I} {v : V} (different : i ≠ j)
      (onI : v ∈ paths i) (onJ : v ∈ paths j) : contact i j = v := by
    simp only [contact, pairClosingContact_eq_of_shared (@unique) different onI onJ,
      Option.map_some, Option.getD_some]
  have patternData {t : TriangleShiftPattern I V} (on : t ∈ patterns) :
      h ≠ t.first ∧ h ≠ t.second ∧ t.first ≠ t.second ∧
      Before paths h t.x t.y ∧ Before paths t.first t.y t.z ∧ Before paths t.second t.z t.x := by
    obtain ⟨_, first, second, distinct, close, leg₁, leg₂⟩ := mem_filter.mp (kept on)
    have lift {i : I} {x y : V} (step : Before (erasePieceIncidences paths initial) i x y) :
        Before paths i x y :=
      listBefore_of_sublist (simple i) (erasePieceIncidences_sublist paths initial i) step
    rw [closes t on] at first second close
    exact ⟨first, second, distinct, lift close, lift leg₁, lift leg₂⟩
  have labels {t : TriangleShiftPattern I V} (on : t ∈ patterns) :
      contact h t.second = t.x ∧ contact h t.first = t.y ∧ contact t.first t.second = t.z := by
    obtain ⟨first, second, distinct, close, leg₁, leg₂⟩ := patternData on
    exact ⟨shared second close.1 leg₂.2.1, shared first close.2.1 leg₁.1,
      shared distinct leg₁.2.1 leg₂.1⟩
  refine ⟨contact h, contact h, contact, ?_, fun _ => labels⟩
  constructor
  · rintro a b on
    obtain ⟨t, listed, rows⟩ := mem_image.mp on
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj rows
    exact ⟨(patternData listed).1, (patternData listed).2.1, (patternData listed).2.2.1⟩
  · intro a b on
    obtain ⟨t, listed, rows⟩ := mem_image.mp on
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj rows
    rw [(labels listed).1, (labels listed).2.1]
    exact (patternData listed).2.2.2.1
  · intro a b on
    obtain ⟨t, listed, rows⟩ := mem_image.mp on
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj rows
    rw [(labels listed).2.1, (labels listed).2.2]
    exact (patternData listed).2.2.2.2.1
  · intro a b on
    obtain ⟨t, listed, rows⟩ := mem_image.mp on
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj rows
    rw [(labels listed).2.2, (labels listed).1]
    exact (patternData listed).2.2.2.2.2

/-- A single original-rank cut gives a support family for any nonempty
set of surviving triangle patterns crossing that cut. -/
theorem exists_cutTriangleSupport_of_patterns [LinearOrder I] [Fintype I] [Fintype V]
    (paths : I → List V) (h : I) (cut : ℕ) (initial : Finset (I × V))
    (patterns : Finset (TriangleShiftPattern I V)) (nonempty : patterns.Nonempty)
    (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j u v⦄, i ≠ j → u ∈ paths i → u ∈ paths j →
      v ∈ paths i → v ∈ paths j → u = v)
    (kept : patterns ⊆ survivingTriangleShiftPatterns paths initial)
    (crossing : ∀ t ∈ patterns, t.closing = h ∧
      (paths h).idxOf t.x < cut ∧ cut ≤ (paths h).idxOf t.y) :
    ∃ earlier later corner, CutTriangleSupport paths h earlier later corner
        (patterns.image fun t => (t.first, t.second)) := by
  classical
  obtain ⟨earlier, later, corner, support, labels⟩ :=
    exists_triangleSupport_of_patterns paths h initial patterns nonempty simple (@unique) kept
      (fun t on => (crossing t on).1)
  refine ⟨earlier, later, corner, ⟨support.different, ?_, support.firstStep, support.secondStep⟩⟩
  intro a b a' b' first second
  obtain ⟨t, listed, rows⟩ := mem_image.mp first
  obtain ⟨t', listed', rows'⟩ := mem_image.mp second
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj rows
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj rows'
  exact ⟨(support.closes first).1, (support.closes second).2.1, by
    rw [(labels t listed).1, (labels t' listed').2.1]
    exact lt_of_lt_of_le (crossing t listed).2.1 (crossing t' listed').2.2⟩

/-- Every nonempty subset of the actual support pairs of a single-cut
family has an edge with a degree-one support row. -/
theorem exists_leaf_in_cut_pattern_support [LinearOrder I] [Fintype I] [Fintype V]
    (paths : I → List V) (h : I) (cut : ℕ) (initial : Finset (I × V))
    (patterns : Finset (TriangleShiftPattern I V)) (nonempty : patterns.Nonempty)
    (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j u v⦄, i ≠ j → u ∈ paths i → u ∈ paths j →
      v ∈ paths i → v ∈ paths j → u = v)
    (free : BridgeFree (Before paths) 5)
    (kept : patterns ⊆ survivingTriangleShiftPatterns paths initial)
    (crossing : ∀ t ∈ patterns, t.closing = h ∧
      (paths h).idxOf t.x < cut ∧ cut ≤ (paths h).idxOf t.y)
    {support : Finset (I × I)} (inside : support ⊆ patterns.image (fun t => (t.first, t.second)))
    (active : support.Nonempty) :
    ∃ a b, (a, b) ∈ support ∧
      ((∀ b', (a, b') ∈ support → b' = b) ∨ (∀ a', (a', b) ∈ support → a' = a)) := by
  obtain ⟨earlier, later, corner, cutSupport⟩ :=
    exists_cutTriangleSupport_of_patterns paths h cut initial patterns nonempty simple (@unique) kept crossing
  exact (cutSupport.mono inside).exists_leaf (@unique) free active

/-- For one closing row, every nonempty set of actual patterns has
strictly fewer patterns than distinct occupied supporting roles. -/
theorem card_triangle_patterns_lt_occupied_support_roles [LinearOrder I] [Fintype I] [Fintype V]
    (paths : I → List V) (h : I) (initial : Finset (I × V))
    (patterns : Finset (TriangleShiftPattern I V)) (nonempty : patterns.Nonempty)
    (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j u v⦄, i ≠ j → u ∈ paths i → u ∈ paths j →
      v ∈ paths i → v ∈ paths j → u = v)
    (free : BridgeFree (Before paths) 5)
    (kept : patterns ⊆ survivingTriangleShiftPatterns paths initial)
    (closes : ∀ t ∈ patterns, t.closing = h) :
    patterns.card < (patterns.image TriangleShiftPattern.first).card +
      (patterns.image TriangleShiftPattern.second).card := by
  classical
  obtain ⟨earlier, later, corner, support, labels⟩ :=
    exists_triangleSupport_of_patterns paths h initial patterns nonempty simple (@unique) kept closes
  let pair (t : TriangleShiftPattern I V) := (t.first, t.second)
  have injective : Set.InjOn pair ↑patterns := by
    intro t ht u hu same
    have first : t.first = u.first := congrArg Prod.fst same
    have second : t.second = u.second := congrArg Prod.snd same
    have hEq := (closes t ht).trans (closes u hu).symm
    obtain ⟨tx, ty, tz⟩ := labels t ht
    obtain ⟨ux, uy, uz⟩ := labels u hu
    have xEq := tx.symm.trans ((congrArg earlier second).trans ux)
    have yEq := ty.symm.trans ((congrArg later first).trans uy)
    have zEq : t.z = u.z := tz.symm.trans ((congrArg (fun r : I × I => corner r.1 r.2) same).trans uz)
    cases t
    cases u
    simp_all
  have size : (patterns.image pair).card = patterns.card := card_image_of_injOn injective
  have nonemptyPairs : (patterns.image pair).Nonempty := nonempty.image _
  have count := support.card_lt_support_roles (@unique) free nonemptyPairs
  rw [size] at count
  simpa only [image_image, Function.comp_def] using count

end OnlineReachabilityPreservers
