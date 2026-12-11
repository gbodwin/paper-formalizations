import OnlineReachabilityPreservers.HalfFiveBoundedLocalPartners

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
variable {V : Type*} [DecidableEq V]

/-- Ordinary size plus one additional unit for each constrained label. -/
def cellLoad (heavy g : Finset V) : ℕ := g.card + (g ∩ heavy).card

private theorem capped_singleton_step {s heavy : Finset V} {link : V → V → Prop} {L : ℕ}
    (pos : 0 < L) {x : V} (fresh : x ∉ s)
    {groups : Finset (Finset V)} (part : CappedPathPartition s link L groups)
    (one : ∀ a ∈ groups, ∀ b ∈ groups, cellLoad heavy a < L → cellLoad heavy b < L → a = b) :
    ∃ gs, CappedPathPartition (insert x s) link L gs ∧
      ∀ a ∈ gs, ∀ b ∈ gs, cellLoad heavy a < L → cellLoad heavy b < L → a = b := by
  classical
  have pick : ∃ g : Finset V, (g ∈ groups ∨ g = ∅) ∧ cellLoad heavy g < L ∧
      ∀ a ∈ groups, cellLoad heavy a < L → a = g := by
    by_cases h : ∃ g ∈ groups, cellLoad heavy g < L
    · obtain ⟨g,hg,lo⟩ := h
      exact ⟨g,.inl hg,lo,fun a ha low => one a ha g hg low lo⟩
    · exact ⟨∅,.inr rfl,by simpa [cellLoad] using pos,fun a ha lo => (h ⟨a,ha,lo⟩).elim⟩
  obtain ⟨g,hg,lo,only⟩ := pick
  let gs := insert (insert x g) (groups.erase g)
  have within {a} (ha : a ∈ groups) : a ⊆ s := by
    intro y hy
    rw [← part.cover]
    exact mem_biUnion.mpr ⟨a,ha,hy⟩
  have sub : g ⊆ s := hg.elim within (fun e => e ▸ empty_subset _)
  have cover {a} (ha : a ∈ groups) : ∃ b ∈ gs, a ⊆ b := by
    by_cases eq : a = g
    · exact ⟨insert x g,mem_insert_self ..,eq ▸ subset_insert ..⟩
    · exact ⟨a,mem_insert_of_mem (mem_erase.mpr ⟨eq,ha⟩),Subset.rfl⟩
  have sep {a} (ha : a ∈ groups.erase g) : Disjoint (insert x g) a := by
    obtain ⟨ne,on⟩ := mem_erase.mp ha
    refine disjoint_left.mpr fun y hy ya => ?_
    rcases mem_insert.mp hy with rfl | gy
    · exact fresh (within on ya)
    rcases hg with h | h
    · exact disjoint_left.mp (part.apart h on ne.symm) gy ya
    · simp [h] at gy
  refine ⟨gs,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · ext y
    constructor
    · intro hy
      obtain ⟨a,ha,ya⟩ := mem_biUnion.mp hy
      rcases mem_insert.mp ha with rfl | old
      · exact insert_subset_insert x sub ya
      · exact mem_insert_of_mem (within (mem_erase.mp old).2 ya)
    · intro hy
      rcases mem_insert.mp hy with rfl | old
      · exact mem_biUnion.mpr ⟨insert y g,mem_insert_self ..,mem_insert_self ..⟩
      rw [← part.cover] at old
      obtain ⟨a,ha,ya⟩ := mem_biUnion.mp old
      obtain ⟨b,hb,ab⟩ := cover ha
      exact mem_biUnion.mpr ⟨b,hb,ab ya⟩
  · intro a ha b hb ne
    rcases mem_insert.mp ha with rfl | oa <;> rcases mem_insert.mp hb with rfl | ob
    · exact (ne rfl).elim
    · exact sep ob
    · exact (sep oa).symm
    · exact part.apart (mem_erase.mp oa).2 (mem_erase.mp ob).2 ne
  · intro a ha
    rcases mem_insert.mp ha with rfl | old
    · exact insert_nonempty ..
    · exact part.nonempty a (mem_erase.mp old).2
  · intro a ha
    rcases mem_insert.mp ha with rfl | old
    · unfold cellLoad at lo
      exact (card_insert_le ..).trans (by omega)
    · exact part.fits a (mem_erase.mp old).2
  · intro y z h
    obtain ⟨a,ha,ya,za⟩ := part.together h
    obtain ⟨b,hb,ab⟩ := cover ha
    exact ⟨b,hb,ab ya,ab za⟩
  · have eq (a) (ha : a ∈ gs) (low : cellLoad heavy a < L) : a = insert x g := by
      rcases mem_insert.mp ha with h | old
      · exact h
      exact ((mem_erase.mp old).1 (only a (mem_erase.mp old).2 low)).elim
    exact fun a ha b hb low small => (eq a ha low).trans (eq b hb small).symm

/-- Pack constrained cells first. Additional singletons fill unused
space, leaving at most one piece below the target load per row. -/
theorem weighted_partition {s heavy : Finset V} {link : V → V → Prop} {L : ℕ}
    (pos : 0 < L) (sub : heavy ⊆ s)
    (can : ∃ gs, CappedPathPartition heavy link L gs) :
    ∃ gs, CappedPathPartition s link L gs ∧
      ∀ a ∈ gs, ∀ b ∈ gs, cellLoad heavy a < L → cellLoad heavy b < L → a = b := by
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases eq : s ⊆ heavy
    · obtain rfl := Subset.antisymm eq sub
      obtain ⟨gs,part,large⟩ := cappedPathPartition_of_pairwise_large _ _ _ can
      have twice (a) (ha : a ∈ gs) : cellLoad s a = a.card + a.card := by
        have inside : a ⊆ s := by
          intro x hx
          rw [← part.cover]
          exact mem_biUnion.mpr ⟨a,ha,hx⟩
        rw [cellLoad,inter_eq_left.mpr inside]
      refine ⟨gs,part,?_⟩
      intro a ha b hb lo hi
      by_contra ne
      have big := large ha hb ne
      rw [twice a ha] at lo
      rw [twice b hb] at hi
      omega
    · obtain ⟨x,hx,off⟩ := not_subset.mp eq
      have rest : heavy ⊆ s.erase x := by
        intro y hy
        exact mem_erase.mpr ⟨fun h => off (h ▸ hy),sub hy⟩
      obtain ⟨gs,part,one⟩ := ih _ (erase_ssubset hx) rest
      simpa only [insert_erase hx] using capped_singleton_step pos (notMem_erase x s) part one

open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

/-- Transport a weighted partition to ordered sublists, counting the
additional units only in the trimming budget. -/
theorem split_of_weighted_capped_path_partitions {V : Type*} [LinearOrder V]
    {p w : ℕ} {rows : Fin p → List V}
    (simple : ∀ i, (rows i).Nodup) (linked : Fin p → V → V → Prop)
    (heavy : Fin p → Finset V)
    (canGroup : ∀ i, ∃ groups, CappedPathPartition (rows i).toFinset (linked i) w groups ∧
      ∀ a ∈ groups, ∀ b ∈ groups, cellLoad (heavy i) a < w → cellLoad (heavy i) b < w → a = b)
    (property : ∀ (sizes : Fin p → ℕ), ((Σₗ i : Fin p, Fin (sizes i)) → List V) → Prop)
    (preserve : ∀ (sizes : Fin p → ℕ) (pieces : (Σₗ i : Fin p, Fin (sizes i)) → List V),
      (∀ i, (pieces i).Nodup) →
      (∀ i, (pieces i).length ≤ w) →
      (∀ {i x}, x ∈ pieces i → x ∈ rows i.fst) →
      (∀ {i x}, x ∈ rows i → ∃ j, j.fst = i ∧ x ∈ pieces j) →
      (∀ {i x y}, Before pieces i x y → Before rows i.fst x y) →
      (∀ {i j x}, i ≠ j → i.fst = j.fst → x ∈ pieces i → x ∈ pieces j → False) →
      (∀ {i j x y}, i.fst = j.fst → x ∈ pieces i → y ∈ pieces j → linked i.fst x y → i = j) →
      property sizes pieces) :
    ∃ (sizes : Fin p → ℕ) (pieces : (Σₗ i : Fin p, Fin (sizes i)) → List V),
      (∀ i, (pieces i).Nodup) ∧ property sizes pieces ∧
      (∀ i, (pieces i).length ≤ w) ∧
      (∑ i, (pieces i).length) = ∑ i, (rows i).length ∧
      ∃ load : (Σₗ i : Fin p, Fin (sizes i)) → ℕ, (∀ i, (pieces i).length ≤ load i) ∧
        (∑ i, load i) ≤ (∑ i, (rows i).length) + ∑ i, (heavy i).card ∧
        ({i ∈ univ | load i < w} : Finset (Σₗ i : Fin p, Fin (sizes i))).card ≤ p := by
  classical
  choose groups partition oneRemainder using canGroup
  let sizes (i : Fin p) := (groups i).card
  let label (i : Fin p) : Fin (sizes i) ≃ ↥(groups i) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (groups i))).symm
  let J := Σₗ i : Fin p, Fin (sizes i)
  let group (j : J) := (label j.fst j.snd).val
  let pieces (j : J) := (rows j.fst).filter (fun x => decide (x ∈ group j))
  have onGroup (j : J) : group j ∈ groups j.fst := (label j.fst j.snd).property
  have subset (j : J) : group j ⊆ (rows j.fst).toFinset := by
    intro x on
    rw [← (partition j.fst).cover]
    exact mem_biUnion.mpr ⟨group j, onGroup j, on⟩
  have occurs (j : J) (x : V) : x ∈ pieces j ↔ x ∈ group j := by
    simp only [pieces, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun on => ⟨List.mem_toFinset.mp (subset j on), on⟩⟩
  have remains (j : J) : (pieces j).Sublist (rows j.fst) := List.filter_sublist
  have pieceSimple (j : J) : (pieces j).Nodup := (remains j).nodup (simple j.fst)
  have length (j : J) : (pieces j).length = (group j).card := by
    rw [← List.toFinset_card_of_nodup (pieceSimple j)]
    exact congrArg card (ext fun x => List.mem_toFinset.trans (occurs j x))
  have different {a b : J} (parent : a.fst = b.fst) (apart : a ≠ b) : group a ≠ group b := by
    obtain ⟨i, a⟩ := a
    obtain ⟨j, b⟩ := b
    change i = j at parent
    subst j
    intro eq
    have same : a = b := (label i).injective (Subtype.ext eq)
    exact apart (by rw [same])
  have disjoint ⦃i j : J⦄ ⦃x : V⦄ (apart : i ≠ j) (parent : i.fst = j.fst)
      (left : x ∈ pieces i) (right : x ∈ pieces j) : False :=
    disjoint_left.mp ((partition i.fst).apart (onGroup i) (parent ▸ onGroup j) (different parent apart))
      ((occurs i x).mp left) ((occurs j x).mp right)
  have step ⦃j : J⦄ ⦃x y : V⦄ (on : Before pieces j x y) : Before rows j.fst x y :=
    listBefore_of_sublist (paths := fun i : J => rows i.fst) (cut := pieces) (simple j.fst) (remains j) on
  have together {i j : J} {x y : V} (parent : i.fst = j.fst) (left : x ∈ pieces i)
      (right : y ∈ pieces j) (link : linked i.fst x y) : i = j := by
    by_contra apart
    obtain ⟨g, on, xIn, yIn⟩ := (partition i.fst).together link
    have sameI : group i = g := by
      by_contra! different
      exact disjoint_left.mp ((partition i.fst).apart (onGroup i) on different) ((occurs i x).mp left) xIn
    have sameJ : group j = g := by
      by_contra! different
      exact disjoint_left.mp ((partition i.fst).apart (parent ▸ onGroup j) on different) ((occurs j y).mp right) yIn
    exact different parent apart (sameI.trans sameJ.symm)
  have covers {i x} (on : x ∈ rows i) : ∃ j : J, j.fst = i ∧ x ∈ pieces j := by
    have present : x ∈ (groups i).biUnion id := (partition i).cover.symm ▸ List.mem_toFinset.mpr on
    obtain ⟨g, found, onG⟩ := mem_biUnion.mp present
    let j : J := ⟨i, (label i).symm ⟨g, found⟩⟩
    refine ⟨j, rfl, (occurs j x).mpr ?_⟩
    change x ∈ (label i ((label i).symm ⟨g, found⟩)).val
    simpa only [Equiv.apply_symm_apply, id_eq] using onG
  have bounded (j : J) : (pieces j).length ≤ w :=
    (length j).trans_le ((partition j.fst).fits _ (onGroup j))
  have legal := preserve sizes pieces pieceSimple bounded (fun {_ _} on => (remains _).subset on) (fun {_ _} h => covers h) (fun {_ _ _} h => step h)
    (fun {_ _ _} apart parent left right => disjoint apart parent left right)
    (fun {_ _ _ _} parent left right link => together parent left right link)
  refine ⟨sizes, pieces, pieceSimple, legal, bounded,
    ?_, ?_⟩
  · change (∑ j : (Σ i : Fin p, Fin (sizes i)), (pieces j).length) = _
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro i _
    calc
      _ = ∑ s : Fin (sizes i), (label i s).val.card :=
        sum_congr rfl (fun s _ => length ⟨i, s⟩)
      _ = ∑ g : ↥(groups i), g.val.card :=
        Fintype.sum_equiv (label i) _ _ fun _ => rfl
      _ = ∑ g ∈ groups i, g.card :=
        (sum_subtype (groups i) (fun _ => Iff.rfl) card).symm
      _ = (rows i).length :=
        (card_biUnion (partition i).apart).symm.trans <|
          ((congrArg card (partition i).cover).trans (List.toFinset_card_of_nodup (simple i)))
  · let load (i : J) := cellLoad (heavy i.fst) (group i)
    refine ⟨load,fun i => (length i).trans_le (Nat.le_add_right ..),?_,?_⟩
    · change (∑ j : (Σ i : Fin p, Fin (sizes i)), load j) ≤ _
      rw [Fintype.sum_sigma, ← sum_add_distrib]
      apply sum_le_sum
      intro i _
      have disj : (↑(groups i) : Set (Finset V)).PairwiseDisjoint (fun g => g ∩ heavy i) := by
        intro a ha b hb ne
        exact ((partition i).apart ha hb ne).mono inter_subset_left inter_subset_left
      have inc : (groups i).biUnion (fun g => g ∩ heavy i) ⊆ heavy i := by
        intro x hx
        obtain ⟨a,_,on⟩ := mem_biUnion.mp hx
        exact (mem_inter.mp on).2
      calc
        _ = ∑ g : ↥(groups i), cellLoad (heavy i) g.val :=
          Fintype.sum_equiv (label i) _ _ fun _ => rfl
        _ = ∑ g ∈ groups i, cellLoad (heavy i) g :=
          (sum_subtype (groups i) (fun _ => Iff.rfl) (cellLoad (heavy i))).symm
        _ ≤ _ := by
          simp only [cellLoad,sum_add_distrib]
          have size : (∑ g ∈ groups i, g.card) = (rows i).length :=
            (card_biUnion (partition i).apart).symm.trans <|
              ((congrArg card (partition i).cover).trans (List.toFinset_card_of_nodup (simple i)))
          rw [size, ← card_biUnion disj]
          exact Nat.add_le_add_left (card_le_card inc) _
    have count : ({i ∈ univ | load i < w} : Finset J).card ≤
        (univ : Finset (Fin p)).card := by
      apply card_le_card_of_injOn (fun j : J => j.fst) (fun _ _ => mem_univ _)
      intro i onI j onJ parent
      change i.fst = j.fst at parent
      by_contra! apart
      have left := (mem_filter.mp onI).2
      have right := (mem_filter.mp onJ).2
      change cellLoad (heavy j.fst) (group j) < w at right
      rw [← parent] at right
      exact different parent apart
        (oneRemainder i.fst (group i) (onGroup i) (group j) (parent ▸ onGroup j) left right)
    simpa only [card_univ, Fintype.card_fin] using count

end OnlineReachabilityPreservers
