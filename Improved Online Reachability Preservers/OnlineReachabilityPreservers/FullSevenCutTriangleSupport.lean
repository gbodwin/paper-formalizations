import OnlineReachabilityPreservers.FullContiguousWalkNormalForms
import OnlineReachabilityPreservers.FullSevenRealizedContactPhases

/-! The rows supporting triangles across one cut have a leaf in every
nonempty subfamily of support edges. -/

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

private theorem CutTriangleSupport.first_ne_second
    (s : CutTriangleSupport paths h earlier later corner edges)
    (unique : ∀ ⦃i j u v⦄, i ≠ j → u ∈ paths i → u ∈ paths j →
      v ∈ paths i → v ∈ paths j → u = v)
    {a b c d : I} (first : (a, b) ∈ edges) (second : (c,d) ∈ edges) : a ≠ d := by
  rintro rfl
  have cross := s.crossed second first
  have same := unique (s.different first).1 cross.1 (s.secondStep second).2.1
    cross.2.1 (s.firstStep first).1
  exact listBefore_ne cross same

private theorem CutTriangleSupport.first_corners_ne
    (s : CutTriangleSupport paths h earlier later corner edges)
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
  rcases listBefore_total (s.crossed one one).1 (s.crossed two two).1 equal with order | order
  · exact noCompetingWalk (v := ![corner a b, earlier b, earlier b']) (a := ![b, h]) short
      (by decide) step' (by intro i; fin_cases i; exact distinct; exact (s.different two).2.1)
      (by intro i; fin_cases i <;> assumption)
  · exact noCompetingWalk (v := ![corner a b, earlier b', earlier b]) (a := ![b', h]) short
      (by decide) step (by intro i; fin_cases i; exact distinct.symm; exact (s.different one).2.1)
      (by intro i; fin_cases i <;> assumption)

private theorem CutTriangleSupport.second_corners_ne
    (s : CutTriangleSupport paths h earlier later corner edges)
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
  rcases listBefore_total (s.crossed one one).2.1 (s.crossed two two).2.1 equal with order | order
  · exact noCompetingWalk (v := ![later a, later a', corner a b]) (a := ![h, a']) short
      (by decide) step (by intro i; fin_cases i; exact (s.different one).1; exact distinct.symm)
      (by intro i; fin_cases i <;> assumption)
  · exact noCompetingWalk (v := ![later a', later a, corner a b]) (a := ![h, a]) short
      (by decide) step' (by intro i; fin_cases i; exact (s.different two).1; exact distinct)
      (by intro i; fin_cases i <;> assumption)

/-- An interior corner on the first leg can meet only a second leg
with one support edge. -/
theorem CutTriangleSupport.middle_first_corner_forces_second_leaf
    (s : CutTriangleSupport paths h earlier later corner edges)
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
    exact cut_triangle_not_later_on_both_legs short (s.different on).2.1 (s.different on).2.2
      (s.first_ne_second (@unique) on' on) hiOff (s.secondStep upper)
      (s.crossed upper on') (s.firstStep on') after later
  · exact cut_triangle_not_earlier_on_both_legs short (s.different on).1 (s.different on).2.2.symm
      separate (s.different lower).2.2.symm (s.secondStep lower)
      (s.crossed lower on') (s.firstStep on') earlier before

/-- An interior corner on the second leg can meet only a first leg
with one support edge. -/
theorem CutTriangleSupport.middle_second_corner_forces_first_leaf
    (s : CutTriangleSupport paths h earlier later corner edges)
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
  · exact cut_triangle_not_later_on_both_legs short (s.different on).2.1 (s.different on).2.2
      (s.different upper).2.2 separate (s.secondStep on')
      (s.crossed on' upper) (s.firstStep upper) later after
  · have loOff : lo ≠ a := fun same => listBefore_ne before (by rw [same])
    exact cut_triangle_not_earlier_on_both_legs short (s.different on).1 (s.different on).2.2.symm
      loOff (s.different on').2.2.symm (s.secondStep on')
      (s.crossed on' lower) (s.firstStep lower) before earlier

/-- Every nonempty family of triangle supports across a common cut has
a supporting row of degree one. The same applies to every subset of
its edges. -/
theorem CutTriangleSupport.exists_leaf
    (s : CutTriangleSupport paths h earlier later corner edges)
    (unique : ∀ ⦃i j u v⦄, i ≠ j → u ∈ paths i → u ∈ paths j →
      v ∈ paths i → v ∈ paths j → u = v)
    (free : BridgeFree (Before paths) 5) (nonempty : edges.Nonempty) :
    ∃ a b, (a, b) ∈ edges ∧
      ((∀ b', (a, b') ∈ edges → b' = b) ∨ (∀ a', (a', b) ∈ edges → a' = a)) := by
  classical
  let short := noShortOtherRowWalk_of_fullFree_unique_le_six paths (@unique) free (by decide)
  have shortFour : NoShortOtherRowWalk paths 4 := by
    intro i x y l bound step
    exact short (by omega) step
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
        differentB.symm (s.different sideA).2.1 (s.crossed sideA sideA).1 (s.crossed on on).1
        backwards (s.secondStep sideA) (s.secondStep on)
      exact (order.2.2.not_ge (earliest (a, b') sideA)).elim
  have onB : Before paths b (corner a b) (corner a' b) := by
    rcases listBefore_total (s.secondStep on).1 (s.secondStep sideB).1
      (s.second_corners_ne (@unique) short on sideB differentA.symm) with natural | backwards
    · exact natural
    · have order := cut_triangle_second_leg_corner_before_contact shortFour differentA
        (s.different on).2.2.symm (s.different on).1
        (s.crossed sideB sideB).2.1 (s.crossed on on).2.1 backwards
        (s.firstStep sideB) (s.firstStep on)
      exact (order.2.2.not_ge (least (a', b) (mem_filter.mpr ⟨sideB, rfl⟩))).elim
  exact cut_triangle_not_later_on_both_legs short (s.different on).2.1 (s.different on).2.2
    (s.first_ne_second (@unique) sideB on) differentB (s.secondStep sideA)
    (s.crossed sideA sideB) (s.firstStep sideB) onA onB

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
    rw [(crossing t on).1] at first second close
    exact ⟨first, second, distinct, lift close, lift leg₁, lift leg₂⟩
  have labels {t : TriangleShiftPattern I V} (on : t ∈ patterns) :
      contact h t.second = t.x ∧ contact h t.first = t.y ∧ contact t.first t.second = t.z := by
    obtain ⟨first, second, distinct, close, leg₁, leg₂⟩ := patternData on
    exact ⟨shared second close.1 leg₂.2.1, shared first close.2.1 leg₁.1,
      shared distinct leg₁.2.1 leg₂.1⟩
  refine ⟨contact h, contact h, contact, ?_⟩
  constructor
  · rintro a b on
    obtain ⟨t, listed, rows⟩ := mem_image.mp on
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj rows
    exact ⟨(patternData listed).1, (patternData listed).2.1, (patternData listed).2.2.1⟩
  · intro a b a' b' first second
    obtain ⟨t, listed, rows⟩ := mem_image.mp first
    obtain ⟨t', listed', rows'⟩ := mem_image.mp second
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj rows
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj rows'
    rw [(labels listed).1, (labels listed').2.1]
    exact ⟨(patternData listed).2.2.2.1.1, (patternData listed').2.2.2.1.2.1,
      lt_of_lt_of_le (crossing t listed).2.1 (crossing t' listed').2.2⟩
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

end OnlineReachabilityPreservers
