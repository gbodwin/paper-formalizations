import OnlineReachabilityPreservers.IncidenceGirthCleaning

/-! Gluing vertex labels between disjoint local-order layers. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph
local notation "Before" => SourceAudit.BeforeIn

/-- A vertex embedding preserves the two bridge exclusions for simple paths. -/
theorem localOrderAdmissible_map_vertex_embedding {I V W : Type*} [LinearOrder I]
    [DecidableEq V] [DecidableEq W] (paths : I → List V) (simple : ∀ i, (paths i).Nodup)
    (embed : V ↪ W) {k : ℕ} {half : Bool} (allowed : localOrderAdmissible half k paths) :
    localOrderAdmissible half k (fun i => (paths i).map embed) := by
  classical
  let mapped (i : I) := (paths i).map embed
  have project {s : ℕ} (b : Bridge (Before mapped) s) :
      ∃ original : Bridge (Before paths) s, original.river = b.river ∧
        ∀ i, original.arc i = b.arc i := by
    obtain ⟨v, _, _⟩ := List.mem_map.mp b.riverStep.1
    let : Nonempty V := ⟨v⟩
    let inv := Function.invFun embed
    have restore (v : V) : inv (embed v) = v := Function.leftInverse_invFun embed.injective v
    have mappedBack (i : I) : (mapped i).map inv = paths i := by
      simp [mapped, List.map_map, Function.comp_def, restore]
    have inRange {i : I} {x : W} (on : x ∈ mapped i) : embed (inv x) = x := by
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp on
      rw [restore]
    have allRange (i : Fin (s + 2)) : embed (inv (b.vertex i)) = b.vertex i := by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact inRange b.riverStep.1
      · exact inRange (b.arcStep j).2.1
    have oldStep {i : I} {x y : W} (step : Before mapped i x y) :
        Before paths i (inv x) (inv y) := by
      have lifted := listBefore_map inv ((mappedBack i).symm ▸ simple i) step
      simpa only [SourceAudit.BeforeIn, mappedBack] using lifted
    let original : Bridge (Before paths) s :=
      ⟨inv ∘ b.vertex, b.arc, b.river,
        fun i j equal => b.distinctVertices (((allRange i).symm.trans (congrArg embed equal)).trans (allRange j)),
        b.distinctArcs, b.river_ne_arc, oldStep b.riverStep, fun i => oldStep (b.arcStep i)⟩
    exact ⟨original, rfl, fun _ => rfl⟩
  cases half
  · intro s small
    exact ⟨fun b => (allowed small).false (project b).choose⟩
  · intro s small b earlier
    obtain ⟨old, river, arcs⟩ := project b
    exact allowed small old (by rwa [river, arcs])

/-- Combine path families after embedding each layer's vertex labels in
a common label set. Different embeddings may share labels. -/
def gluedListFamilies {I V W C : Type*} (paths : C → I → List V) (embed : C → V ↪ W)
    (i : I ×ₗ C) : List W :=
  (paths (ofLex i).2 (ofLex i).1).map (embed (ofLex i).2)

/-- Gluing vertices preserves simple rows, since each embedding is
injective within its own layer. -/
theorem gluedListFamilies_simple {I V W C : Type*} (paths : C → I → List V)
    (embed : C → V ↪ W) (simple : ∀ c i, (paths c i).Nodup) (i : I ×ₗ C) :
    (gluedListFamilies paths embed i).Nodup :=
  (simple (ofLex i).2 (ofLex i).1).map (embed (ofLex i).2).injective

/-- Gluing vertices leaves the exact incidence mass unchanged. -/
theorem gluedListFamilies_mass {I V W C : Type*} [Fintype I] [Fintype C]
    (paths : C → I → List V) (embed : C → V ↪ W) :
    (∑ i, (gluedListFamilies paths embed i).length) = ∑ c, ∑ i, (paths c i).length := by
  calc
    _ = ∑ i : I × C, (gluedListFamilies paths embed (toLex i)).length :=
      (Equiv.sum_comp (toLex : I × C ≃ I ×ₗ C) _).symm
    _ = _ := by rw [Fintype.sum_prod_type, Finset.sum_comm]; simp [gluedListFamilies]

/-- Distinct layers sharing a label in rows with at least two vertices
may be glued if one of the two layer vertices is on no short support
cycle. A short bridge then projects to one layer. -/
theorem gluedListFamilies_admissible_of_safe_shared_labels
    {I V W C : Type*} [LinearOrder I] [LinearOrder C] [DecidableEq V] [DecidableEq W]
    (paths : C → I → List V) (embed : C → V ↪ W) (simple : ∀ c i, (paths c i).Nodup)
    (support : C → List W)
    (contained : ∀ c i w, w ∈ (paths c i).map (embed c) → w ∈ support c)
    {k : ℕ} {half : Bool} (allowed : ∀ c, localOrderAdmissible half k (paths c))
    (safe : ∀ c e i j w, c ≠ e →
      2 ≤ (paths c i).length → 2 ≤ (paths e j).length →
      w ∈ (paths c i).map (embed c) → w ∈ (paths e j).map (embed e) →
      NoShortCycleAt (pathIncidenceGraph support) k (.inl c) ∨
      NoShortCycleAt (pathIncidenceGraph support) k (.inl e)) :
    localOrderAdmissible half k (gluedListFamilies paths embed) := by
  let mapped (c : C) (i : I) := (paths c i).map (embed c)
  let pieces := gluedListFamilies paths embed
  let owner (i : I ×ₗ C) := (ofLex i).2
  let parent (i : I ×ₗ C) := (ofLex i).1
  have mappedAllowed (c : C) : localOrderAdmissible half k (mapped c) :=
    localOrderAdmissible_map_vertex_embedding (paths c) (simple c) (embed c) (allowed c)
  have project {s : ℕ} (b : Bridge (Before pieces) s) (small : s + 2 ≤ k) :
      ∃ original : Bridge (Before (mapped (owner b.river))) s,
        original.river = parent b.river ∧ ∀ i, original.arc i = parent (b.arc i) := by
    have within {i w} (member : w ∈ pieces i) : w ∈ support (owner i) :=
      contained _ _ _ member
    have usedAt {i : I ×ₗ C} {x y : W} (step : Before pieces i x y) :
        2 ≤ (mapped (owner i) (parent i)).length := by
      have right := List.idxOf_lt_length_of_mem step.2.1
      have before := step.2.2
      change 2 ≤ (pieces i).length
      omega
    have anyOwner {tag : I ×ₗ C} (used : tag = b.river ∨ ∃ i, tag = b.arc i) :
        ∀ j : I ×ₗ C, (j = b.river ∨ ∃ i, j = b.arc i) →
          NoShortCycleAt (pathIncidenceGraph support) k (.inl (owner tag)) → owner j = owner b.river := by
      intro j occurs localSafe
      rcases occurs with rfl | ⟨i, rfl⟩
      · rfl
      · exact b.owners_eq_river_of_one_owner_no_short_cycle owner within small tag used localSafe i
    have neighbor {i j : I ×ₗ C} {x y v z w : W}
        (used : i = b.river ∨ ∃ a, i = b.arc a)
        (used' : j = b.river ∨ ∃ a, j = b.arc a)
        (earlier : Before pieces i x y) (later : Before pieces j v z)
        (shared : w ∈ pieces i) (shared' : w ∈ pieces j) : owner i = owner j := by
      by_contra differs
      obtain left | right := safe (owner i) (owner j) (parent i) (parent j) w differs
        (by simpa [mapped] using usedAt earlier) (by simpa [mapped] using usedAt later) shared shared'
      · exact differs ((anyOwner used i used left).trans (anyOwner used j used' left).symm)
      · exact differs ((anyOwner used' i used right).trans (anyOwner used' j used' right).symm)
    have constant (i : Fin (s + 1)) : owner (b.arc i) = owner b.river := by
      induction i using Fin.induction with
      | zero =>
        exact neighbor (Or.inr ⟨0, rfl⟩) (Or.inl rfl) (b.arcStep 0) b.riverStep
          (b.arcStep 0).1 b.riverStep.1
      | succ i ih =>
        have shared : b.vertex (i.castSucc.succ) ∈ pieces (b.arc i.succ) := (b.arcStep i.succ).1
        exact (neighbor (Or.inr ⟨i.succ, rfl⟩) (Or.inr ⟨i.castSucc, rfl⟩)
          (b.arcStep i.succ) (b.arcStep i.castSucc) shared (b.arcStep i.castSucc).2.1).trans ih
    have sameRow {i j : I ×ₗ C} (sameParent : parent i = parent j) (sameOwner : owner i = owner j) : i = j :=
      ofLex.injective (Prod.ext sameParent sameOwner)
    have step {i x y} (before : Before pieces i x y) : Before (mapped (owner i)) (parent i) x y := before
    let original : Bridge (Before (mapped (owner b.river))) s :=
      ⟨b.vertex, parent ∘ b.arc, parent b.river, b.distinctVertices,
        fun i j eq => b.distinctArcs (sameRow eq ((constant i).trans (constant j).symm)),
        fun i eq => b.river_ne_arc i (sameRow eq (constant i).symm),
        step b.riverStep, fun i => constant i ▸ step (b.arcStep i)⟩
    exact ⟨original, rfl, fun _ => rfl⟩
  cases half
  · intro s small
    exact ⟨fun b => (mappedAllowed (owner b.river) small).false (project b small).choose⟩
  · intro s small b earlier
    obtain ⟨old, river, arcs⟩ := project b small
    apply mappedAllowed (owner b.river) small old
    rw [river, arcs]
    rcases Prod.Lex.lt_iff.mp earlier with older | ⟨same, _⟩
    · exact older
    · exact (old.river_ne_arc (Fin.last s) (river.trans (same.symm.trans (arcs _).symm))).elim

/-- Girth above twice the cutoff suffices for gluing the layers. -/
theorem gluedListFamilies_admissible_of_girth
    {I V W C : Type*} [LinearOrder I] [LinearOrder C] [DecidableEq V] [DecidableEq W]
    (paths : C → I → List V) (embed : C → V ↪ W) (simple : ∀ c i, (paths c i).Nodup)
    (support : C → List W)
    (contained : ∀ c i w, w ∈ (paths c i).map (embed c) → w ∈ support c)
    {k : ℕ} {half : Bool} (allowed : ∀ c, localOrderAdmissible half k (paths c))
    (girth : ((2 * k : ℕ) : ℕ∞) < (pathIncidenceGraph support).egirth) :
    localOrderAdmissible half k (gluedListFamilies paths embed) := by
  refine gluedListFamilies_admissible_of_safe_shared_labels paths embed simple support contained allowed ?_
  intro c _ _ _ _ _ _ _ _ _
  exact Or.inl fun _ cycle => ENat.natCast_lt_natCast.mp (girth.trans_le cycle.egirth_le_length)

end OnlineReachabilityPreservers
