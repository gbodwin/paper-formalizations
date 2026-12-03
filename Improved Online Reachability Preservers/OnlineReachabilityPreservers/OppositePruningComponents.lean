import OnlineReachabilityPreservers.HalfFivePruningParity

/-! Charge omitted occurrences inside classes that contain their reverse partners. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Each omitted incidence has a distinct retained witness on an
opposite comparison. None of these witnesses is a pruned path start. -/
theorem exists_opposite_pruning_partner_matching {V : Type*} [DecidableEq V] {p k : ℕ}
    (paths : Fin p → List V) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) k) (large : 3≤k) (v : V) :
    let orig := occurrences (fun i => (paths i).toFinset) v
    let kept := occurrences (fun i => (removeOppositeIntersections paths i).toFinset) v
    let starts := occurrences (fun i => ((removeOppositeIntersections paths i).take 1).toFinset) v
    let omitted := orig\kept
    ∃ earlier : omitted → Fin p, Function.Injective earlier ∧
      ∀ i, earlier i∈kept\starts ∧ LaterReversePartner paths v (earlier i) i.val := by
  classical
  let orig := occurrences (fun i => (paths i).toFinset) v
  let kept := occurrences (fun i => (removeOppositeIntersections paths i).toFinset) v
  let starts := occurrences (fun i => ((removeOppositeIntersections paths i).take 1).toFinset) v
  let omitted := orig\kept
  have partner (i : omitted) : ∃ j : Fin p, ∃ u,
      j < i.val ∧ Before paths i.val v u ∧ Before (removeOppositeIntersections paths) j u v := by
    obtain ⟨present,miss⟩ := mem_sdiff.mp i.property
    have old : v∈paths i := List.mem_toFinset.mp ((mem_occurrences (marks := fun i => (paths i).toFinset)).mp present)
    by_contra! none
    apply miss
    refine mem_occurrences.mpr (List.mem_toFinset.mpr ((removeOppositeIntersections_mem paths i v).mpr ⟨old,?_⟩))
    rintro ⟨j,earlier,u,forward,backward⟩
    exact none j u earlier forward backward
  let witness (i : omitted) := Classical.choose (partner i)
  have valid (i : omitted) : ∃ u, witness i < i.val ∧ Before paths i.val v u ∧
      Before (removeOppositeIntersections paths) (witness i) u v := Classical.choose_spec (partner i)
  have edge (i : omitted) : LaterReversePartner paths v (witness i) i.val := by
    obtain ⟨u,earlier,forward,backward⟩ := valid i
    exact ⟨earlier,u,removeOppositeIntersections_before simple backward,forward⟩
  refine ⟨witness,fun i j eq => Subtype.ext (laterReversePartner_unique free large (edge i) (eq.symm ▸ edge j)),?_⟩
  intro i
  obtain ⟨u,_,_,backward⟩ := valid i
  refine ⟨mem_sdiff.mpr ⟨mem_occurrences.mpr (List.mem_toFinset.mpr backward.2.1),?_⟩,edge i⟩
  intro beginning
  have head : v∈(removeOppositeIntersections paths (witness i)).take 1 :=
    List.mem_toFinset.mp ((mem_occurrences (marks := fun i =>
      ((removeOppositeIntersections paths i).take 1).toFinset)).mp beginning)
  have order := backward.2.2
  cases row : removeOppositeIntersections paths (witness i) with
  | nil => simp [row] at head
  | cons x xs =>
    have equal : v=x := by simpa [row] using head
    subst x
    simp [row] at order

/-- The local pruning bound holds in any class closed under reverse-partner
edges at the selected vertex. Thus rounding can occur inside each tag. -/
theorem removeOppositeIntersections_degree_with_starts_in_class {V A : Type*}
    [DecidableEq V] [DecidableEq A] {p k : ℕ} (paths : Fin p → List V)
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) k) (large : 3≤k)
    (v : V) (label : Fin p → A)
    (closed : ∀ {i j}, LaterReversePartner paths v i j → label i = label j) (a : A) :
    let orig := (occurrences (fun i => (paths i).toFinset) v).filter (fun i => label i = a)
    let kept := (occurrences (fun i => (removeOppositeIntersections paths i).toFinset) v).filter
      (fun i => label i = a)
    let starts := (occurrences (fun i => ((removeOppositeIntersections paths i).take 1).toFinset) v).filter
      (fun i => label i = a)
    orig.card + starts.card + (orig.card + starts.card)%2 ≤ 2*kept.card := by
  classical
  dsimp only
  let orig := (occurrences (fun i => (paths i).toFinset) v).filter (fun i => label i = a)
  let kept := (occurrences (fun i => (removeOppositeIntersections paths i).toFinset) v).filter
    (fun i => label i = a)
  let starts := (occurrences (fun i => ((removeOppositeIntersections paths i).take 1).toFinset) v).filter
    (fun i => label i = a)
  have origMem (i : Fin p) : i∈orig ↔ v∈paths i ∧ label i=a := by simp [orig,mem_occurrences]
  have keptMem (i : Fin p) : i∈kept ↔ v∈removeOppositeIntersections paths i ∧ label i=a := by
    simp [kept,mem_occurrences]
  have startsMem (i : Fin p) : i∈starts ↔ v∈(removeOppositeIntersections paths i).take 1 ∧ label i=a := by
    simp [starts,mem_occurrences]
  have inside : kept⊆orig := fun i hi => by
    obtain ⟨on,label⟩ := (keptMem i).mp hi
    exact (origMem i).mpr ⟨(removeOppositeIntersections_sublist paths i).subset on,label⟩
  have startsInside : starts⊆kept := fun i hi => by
    obtain ⟨on,label⟩ := (startsMem i).mp hi
    exact (keptMem i).mpr ⟨(List.take_sublist _ _).subset on,label⟩
  let omitted := orig\kept
  let allOriginal := occurrences (fun i => (paths i).toFinset) v
  let allKept := occurrences (fun i => (removeOppositeIntersections paths i).toFinset) v
  let allStarts := occurrences (fun i => ((removeOppositeIntersections paths i).take 1).toFinset) v
  let allOmitted := allOriginal\allKept
  obtain ⟨witness,injective,valid⟩ := exists_opposite_pruning_partner_matching paths simple free large v
  have lift (i : omitted) : i.val ∈ allOmitted := by
    obtain ⟨on,miss⟩ := mem_sdiff.mp i.property
    obtain ⟨present,same⟩ := mem_filter.mp on
    exact mem_sdiff.mpr ⟨present,fun retained => miss (mem_filter.mpr ⟨retained,same⟩)⟩
  let restrict (i : omitted) : allOmitted := ⟨i.val,lift i⟩
  let charge (i : omitted) := witness (restrict i)
  have remaining (i : omitted) : charge i ∈ kept\starts := by
    obtain ⟨whereKept,edge⟩ := valid (restrict i)
    have inSameClass : label (charge i)=a :=
      (closed edge).trans ((origMem i).mp (mem_sdiff.mp i.property).1).2
    have present : charge i ∈ allKept := (mem_sdiff.mp whereKept).1
    have notStart : charge i ∉ allStarts := (mem_sdiff.mp whereKept).2
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨present,inSameClass⟩,
      fun other => notStart (mem_filter.mp other).1⟩
  have loss : omitted.card ≤ (kept\starts).card := by
    rw [← card_attach]
    apply card_le_card_of_injOn charge (fun i _ => remaining i)
    intro i _ j _ same
    exact Subtype.ext (congrArg (fun row : allOmitted => row.val) (injective same))
  have originalCount := card_sdiff_add_card_eq_card inside
  have keptCount := card_sdiff_add_card_eq_card startsInside
  change (orig\kept).card ≤ (kept\starts).card at loss
  change orig.card + starts.card + (orig.card + starts.card)%2 ≤ 2*kept.card
  omega

/-- The terminal row reached by repeatedly following a later reverse
partner. The strict arrival order ensures that the recursion stops. -/
noncomputable def reversePartnerTerminal {V : Type*} [DecidableEq V] {p : ℕ}
    (paths : Fin p → List V) (v : V) (i : Fin p) : Fin p := by
  classical
  exact if next : ∃ j, LaterReversePartner paths v i j then
    reversePartnerTerminal paths v (Classical.choose next)
  else i
termination_by p-i.val
decreasing_by
  have later := (Classical.choose_spec next).1
  omega

theorem reversePartnerTerminal_eq_of_partner {V : Type*} [DecidableEq V] {p k : ℕ}
    {paths : Fin p → List V} (free : HalfBridgeFree (Before paths) k) (large : 3≤k)
    {v : V} {i j : Fin p} (edge : LaterReversePartner paths v i j) :
    reversePartnerTerminal paths v i = reversePartnerTerminal paths v j := by
  classical
  have existsNext : ∃ a, LaterReversePartner paths v i a := ⟨j,edge⟩
  nth_rw 1 [reversePartnerTerminal]
  rw [dite_eq_left existsNext, laterReversePartner_unique free large (Classical.choose_spec existsNext) edge]

private theorem fiber_card_sum {A : Type*} [Fintype A] [DecidableEq A] {p : ℕ}
    (rows : Finset (Fin p)) (classify : Fin p → A) :
    (∑ a, (rows.filter fun i => classify i=a).card)=rows.card :=
  (card_eq_sum_card_fiberwise (f := classify) (t := univ) (fun _ _ => mem_univ _)).symm

/-- The exact parity contribution obtained by rounding after grouping
rows by the terminal reverse partner at this vertex. -/
noncomputable def reversePartnerClassParity {V : Type*} [DecidableEq V] {p : ℕ}
    (paths : Fin p → List V) (v : V) : ℕ :=
  ∑ a : Fin p, (((occurrences (fun i => (paths i).toFinset) v).filter
      (fun i => reversePartnerTerminal paths v i=a)).card +
    ((occurrences (fun i => ((removeOppositeIntersections paths i).take 1).toFinset) v).filter
      (fun i => reversePartnerTerminal paths v i=a)).card)%2

/-- Summing the sharper rounding over the terminal classes at one vertex. -/
theorem removeOppositeIntersections_degree_with_terminal_parity {V : Type*} [DecidableEq V] {p k : ℕ}
    (paths : Fin p → List V) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) k) (large : 3≤k) (v : V) :
    (occurrences (fun i => (paths i).toFinset) v).card +
      (occurrences (fun i => ((removeOppositeIntersections paths i).take 1).toFinset) v).card +
      reversePartnerClassParity paths v ≤
      2*(occurrences (fun i => (removeOppositeIntersections paths i).toFinset) v).card := by
  let original := occurrences (fun i => (paths i).toFinset) v
  let kept := occurrences (fun i => (removeOppositeIntersections paths i).toFinset) v
  let starts := occurrences (fun i => ((removeOppositeIntersections paths i).take 1).toFinset) v
  let label := reversePartnerTerminal paths v
  let originalBy (a : Fin p) := (original.filter fun i => label i=a).card
  let startsBy (a : Fin p) := (starts.filter fun i => label i=a).card
  let keptBy (a : Fin p) := (kept.filter fun i => label i=a).card
  have each (a : Fin p) : originalBy a+startsBy a+(originalBy a+startsBy a)%2 ≤ 2*keptBy a :=
    removeOppositeIntersections_degree_with_starts_in_class paths simple free large v label
      (fun {_ _} => reversePartnerTerminal_eq_of_partner free large) a
  have total := sum_le_sum (fun a (_ : a ∈ (univ : Finset (Fin p))) => each a)
  have originalCount : (∑ a, originalBy a)=original.card := fiber_card_sum original label
  have startsCount : (∑ a, startsBy a)=starts.card := fiber_card_sum starts label
  have keptCount : (∑ a, keptBy a)=kept.card := fiber_card_sum kept label
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,originalCount,startsCount,keptCount] at total
  exact total

private theorem sum_mod_two_le_sum_mods {A : Type*} (s : Finset A) (w : A → ℕ) :
    (∑ a ∈ s, w a)%2≤∑ a ∈ s, w a%2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s outside ih =>
    rw [sum_insert outside,sum_insert outside]
    have split : (w a+(∑ x ∈ s, w x))%2 ≤ (w a)%2+((∑ x ∈ s, w x)%2) := by omega
    exact split.trans (Nat.add_le_add_left ih _)

/-- Rounding separately in the terminal classes never gives less credit
than rounding only once at the vertex. -/
theorem reversePartnerClassParity_ge_vertex_parity {V : Type*} [DecidableEq V] {p : ℕ}
    (paths : Fin p → List V) (v : V) :
    ((occurrences (fun i => (paths i).toFinset) v).card+
      (occurrences (fun i => ((removeOppositeIntersections paths i).take 1).toFinset) v).card)%2 ≤
      reversePartnerClassParity paths v := by
  let original := occurrences (fun i => (paths i).toFinset) v
  let starts := occurrences (fun i => ((removeOppositeIntersections paths i).take 1).toFinset) v
  let label := reversePartnerTerminal paths v
  let w (a : Fin p) := (original.filter fun i => label i=a).card+(starts.filter fun i => label i=a).card
  calc
    _ = (∑ a, w a)%2 := by
      dsimp only [w]
      rw [sum_add_distrib,fiber_card_sum original label,fiber_card_sum starts label]
    _ ≤ _ := sum_mod_two_le_sum_mods univ w

/-- Sum the terminal-class rounding over the vertices. -/
theorem removeOppositeIntersections_mass_with_terminal_start_parity {V : Type*}
    [Fintype V] [DecidableEq V] {p k : ℕ} (paths : Fin p → List V)
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) k) (large : 3≤k) :
    (∑ i, (paths i).length)+(∑ i, ((removeOppositeIntersections paths i).take 1).toFinset.card)+
      (∑ v, reversePartnerClassParity paths v) ≤ 2*(∑ i, (removeOppositeIntersections paths i).length) := by
  let original (i : Fin p) := (paths i).toFinset
  let kept (i : Fin p) := (removeOppositeIntersections paths i).toFinset
  let starts (i : Fin p) := ((removeOppositeIntersections paths i).take 1).toFinset
  have oldLength (i : Fin p) : (original i).card = (paths i).length :=
    List.toFinset_card_of_nodup (simple i)
  have newLength (i : Fin p) : (kept i).card = (removeOppositeIntersections paths i).length :=
    List.toFinset_card_of_nodup ((removeOppositeIntersections_sublist paths i).nodup (simple i))
  change (∑ i, (paths i).length)+(∑ i, (starts i).card)+(∑ v, reversePartnerClassParity paths v)≤_
  simp only [← oldLength, ← newLength, ← sum_occurrences original, ← sum_occurrences kept,
    ← sum_occurrences starts, ← sum_add_distrib, mul_sum]
  exact sum_le_sum (fun v _ => removeOppositeIntersections_degree_with_terminal_parity paths simple free large v)

/-- Round separately by terminal reverse partner, then pay the exact
integer lower-cap charges at half cutoff five. -/
theorem regularization_list_frozen_half_five_of_terminal_parity_charge {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (room : let M := ∑ i, (paths i).length
      let T := M+(univ.filter fun i => paths i≠[]).card+(∑ v, reversePartnerClassParity paths v)
      4*T^2+124*M*frozenLowerPeelCharge n p M < 62*M*T) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  have credit := removeOppositeIntersections_mass_with_terminal_start_parity paths simple free (by decide)
  rw [opposite_pruning_start_mass paths simple] at credit
  exact regularization_list_frozen_half_five_of_pruned_mass_charge paths simple free hn hp dense long credit room

/-- The terminal-class charge criterion gives distinct nonempty witnesses
when the original rows are distinct and nonempty. -/
theorem regularization_literal_frozen_half_five_of_terminal_parity_charge {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup) (free : HalfBridgeFree (Before paths) 5)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (room : let M := ∑ i, (paths i).length
      let T := M+p+(∑ v, reversePartnerClassParity paths v)
      4*T^2+124*M*frozenLowerPeelCharge n p M < 62*M*T) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  have nonempty (i : Fin p) := (valid i).1
  have active : (univ.filter fun i : Fin p => paths i≠[]).card=p := by simp [nonempty]
  obtain ⟨v,vFit,q,qFit,clean,injective,cleanNonempty,simple,allowed,retained,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (k := 5) (retention := 8)
      paths distinct nonempty (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_terminal_parity_charge paths (fun i => (valid i).2)
        free hn hp dense long (by simpa only [active] using room))
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨cleanNonempty i,simple i⟩,allowed,retained,upper,caps⟩

end OnlineReachabilityPreservers
