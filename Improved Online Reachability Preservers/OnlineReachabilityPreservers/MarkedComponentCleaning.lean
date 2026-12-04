import OnlineReachabilityPreservers.IncidenceComponentPacking
import OnlineReachabilityPreservers.MarkedCycleSupportErasure

/-! Pack the components of the marked-pair graphs at the original
degree and length widths and trim within the original budgets. -/

namespace OnlineReachabilityPreservers

open Finset SimpleGraph
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

/-- Join two occupied rows at a vertex if their incidences form a
marked cycle pair. -/
def markedDegreeGroupGraph {n p : ℕ} (paths : Fin p → List (Fin n)) (k : ℕ) (v : Fin n) :
    SimpleGraph (occurrences (fun i => (paths i).toFinset) v) where
  Adj a b := a ≠ b ∧ RootedCycleEdgePair (pathIncidenceGraph paths) (2*k) (.inr v)
    s(Sum.inr v,Sum.inl a.val) s(Sum.inr v,Sum.inl b.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Join two vertices within a row if their incidences form a marked
cycle pair. -/
def markedRowGroupGraph {I V : Type*} [DecidableEq V] (paths : I → List V) (k : ℕ) (i : I) :
    SimpleGraph ((paths i).toFinset) where
  Adj x y := x ≠ y ∧ RootedCycleEdgePair (pathIncidenceGraph paths) (2*k) (.inl i)
    s(Sum.inl i,Sum.inr x.val) s(Sum.inl i,Sum.inr y.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Use exactly the vertex copies occupied by the component packing
bins. Unused original vertices have no copies. -/
abbrev MarkedComponentVertex {n p : ℕ} (paths : Fin p → List (Fin n)) (k D : ℕ) :=
  Σₗ v : Fin n, Fin (packedComponentBins (markedDegreeGroupGraph paths k v) D).length

private noncomputable def markedComponentCopy {n p : ℕ}
    (paths : Fin p → List (Fin n)) (k D : ℕ) (i : Fin p) (v : {v // v ∈ paths i}) :
    MarkedComponentVertex paths k D := by
  let seen : occurrences (fun j => (paths j).toFinset) v.val :=
    ⟨i,(mem_occurrences (marks := fun j => (paths j).toFinset)).mpr (List.mem_toFinset.mpr v.property)⟩
  exact ⟨v.val,packedComponentIndex (markedDegreeGroupGraph paths k v.val) D seen⟩

/-- Replace each occurrence with its component bin. The comparison
order in each row is preserved. -/
noncomputable def markedComponentCopiedPaths {n p : ℕ}
    (paths : Fin p → List (Fin n)) (k D : ℕ) (i : Fin p) :
    List (MarkedComponentVertex paths k D) :=
  (paths i).attach.map (markedComponentCopy paths k D i)

theorem markedComponentCopiedPaths_project {n p : ℕ}
    (paths : Fin p → List (Fin n)) (k D : ℕ) (i : Fin p) :
    ((markedComponentCopiedPaths paths k D i).map
      (fun v : MarkedComponentVertex paths k D => v.fst)) = paths i := by
  unfold markedComponentCopiedPaths
  rw [List.map_map]
  exact List.attach_map_subtype_val _

private theorem markedComponentCopiedPaths_mem {n p k D : ℕ} {paths : Fin p → List (Fin n)}
    {i : Fin p} {v : MarkedComponentVertex paths k D}
    (on : v ∈ markedComponentCopiedPaths paths k D i) :
    ∃ h : i ∈ occurrences (fun j => (paths j).toFinset) v.fst,
      v.snd = packedComponentIndex (markedDegreeGroupGraph paths k v.fst) D ⟨i,h⟩ := by
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp on
  exact ⟨_,rfl⟩

theorem markedComponentCopiedPaths_degree_of_local_room {n p k D b : ℕ} {paths : Fin p → List (Fin n)}
    (fit : b ≤ D)
    (room : ∀ v, (occurrences (fun i => (paths i).toFinset) v).card ≤ D ∨
      ∀ c, (packingComponentVertices (markedDegreeGroupGraph paths k v) c).card ≤ b)
    (v : MarkedComponentVertex paths k D) :
    (occurrences (fun i => (markedComponentCopiedPaths paths k D i).toFinset) v).card ≤ D := by
  let G := markedDegreeGroupGraph paths k v.fst
  let bin := (packedComponentBins G D)[v.snd]
  have onBin : bin ∈ packedComponentBins G D := List.getElem_mem v.snd.isLt
  have contained : occurrences (fun i => (markedComponentCopiedPaths paths k D i).toFinset) v ⊆
      (bin.map Subtype.val).toFinset := by
    intro i on
    have present : v ∈ markedComponentCopiedPaths paths k D i :=
      List.mem_toFinset.mp ((mem_occurrences (marks :=
        fun j => (markedComponentCopiedPaths paths k D j).toFinset)).mp on)
    obtain ⟨h,tag⟩ := markedComponentCopiedPaths_mem present
    have member : (⟨i,h⟩ : occurrences (fun j => (paths j).toFinset) v.fst) ∈ bin := by
      change _ ∈ (packedComponentBins G D).get v.snd
      rw [tag]
      exact packedComponentIndex_mem G D ⟨i,h⟩
    exact List.mem_toFinset.mpr (List.mem_map_of_mem member)
  exact (card_le_card contained).trans <|
    (List.toFinset_card_le _).trans (by simpa only [List.length_map] using
      (packedComponentBins_width_and_count_of_local_room G fit (by simpa only [Fintype.card_coe] using room v.fst)).1 _ onBin)

theorem markedComponentCopiedPaths_degree {n p k D b : ℕ} {paths : Fin p → List (Fin n)}
    (fit : b ≤ D)
    (room : ∀ v c, (packingComponentVertices (markedDegreeGroupGraph paths k v) c).card ≤ b)
    (v : MarkedComponentVertex paths k D) :
    (occurrences (fun i => (markedComponentCopiedPaths paths k D i).toFinset) v).card ≤ D :=
  markedComponentCopiedPaths_degree_of_local_room fit (fun v => Or.inr (room v)) v

theorem markedComponentCopiedPaths_admissible {n p k D : ℕ} {half : Bool}
    {paths : Fin p → List (Fin n)} (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) :
    localOrderAdmissible half k (markedComponentCopiedPaths paths k D) := by
  classical
  let copies := markedComponentCopiedPaths paths k D
  let project : MarkedComponentVertex paths k D → Fin n := Sigma.fst
  have shape (i : Fin p) : (copies i).map project = paths i :=
    markedComponentCopiedPaths_project paths k D i
  have members {i x} (on : x ∈ copies i) : project x ∈ paths i := by
    rw [← shape i]
    exact List.mem_map_of_mem on
  have oneCopy {i j x y} (one : x ∈ copies i) (two : y ∈ copies j)
      (row : i = j) (vertex : project x = project y) : i = j ∧ x = y := by
    subst j
    exact ⟨rfl,List.inj_on_of_nodup_map ((shape i).symm ▸ simple i) one two vertex⟩
  apply localOrderAdmissible_of_marked_cycle_pair_projection allowed id project monotone_id
    (fun {_ _} => members) (fun {_ _ _ _} => oneCopy)
  · intro i x y step
    have before := listBefore_map project ((shape i).symm ▸ simple i) step
    simpa only [SourceAudit.BeforeIn,shape] using before
  · rintro (i|⟨v,x⟩) (j|⟨w,y⟩) a b root aEdge bEdge pair
    · exact congrArg Sum.inl (Sum.inl.inj root)
    · cases root
    · cases root
    · have same : v = w := Sum.inr.inj root
      subst w
      cases a with
      | inr a => exact aEdge.elim
      | inl a =>
        cases b with
        | inr b => exact bEdge.elim
        | inl b =>
          change (⟨v,x⟩ : MarkedComponentVertex paths k D) ∈ copies a at aEdge
          change (⟨v,y⟩ : MarkedComponentVertex paths k D) ∈ copies b at bEdge
          obtain ⟨ha,tagA⟩ := markedComponentCopiedPaths_mem aEdge
          obtain ⟨hb,tagB⟩ := markedComponentCopiedPaths_mem bEdge
          let G := markedDegreeGroupGraph paths k v
          let left : occurrences (fun i => (paths i).toFinset) v := ⟨a,ha⟩
          let right : occurrences (fun i => (paths i).toFinset) v := ⟨b,hb⟩
          have sameComp : G.connectedComponentMk left = G.connectedComponentMk right := by
            by_cases eq : left = right
            · exact congrArg G.connectedComponentMk eq
            · exact ConnectedComponent.connectedComponentMk_eq_of_adj (G := G) ⟨eq,pair⟩
          have tags : x = y := tagA.trans ((packedComponentIndex_eq_of_component_eq G D sameComp).trans tagB.symm)
          exact congrArg (fun z => Sum.inr (⟨v,z⟩ : MarkedComponentVertex paths k D)) tags

/-- Use the row and then bin as the arrival order of the packed rows. -/
abbrev MarkedComponentRow {I V : Type*} [DecidableEq V]
    (paths : I → List V) (k L : ℕ) :=
  Σₗ i : I, Fin (packedComponentBins (markedRowGroupGraph paths k i) L).length

/-- Put each component into its allocated bin, then filter the parent
row to keep its comparisons in the original order. -/
noncomputable def markedComponentPackedRows {I V : Type*} [DecidableEq V]
    (paths : I → List V) (k L : ℕ) (i : MarkedComponentRow paths k L) : List V := by
  classical
  exact (paths i.fst).filter fun v => decide (∃ h : v ∈ (paths i.fst).toFinset,
    packedComponentIndex (markedRowGroupGraph paths k i.fst) L ⟨v,h⟩ = i.snd)

theorem markedComponentPackedRows_sublist {I V : Type*} [DecidableEq V]
    (paths : I → List V) (k L : ℕ) (i : MarkedComponentRow paths k L) :
    (markedComponentPackedRows paths k L i).Sublist (paths i.fst) := List.filter_sublist

private theorem mem_markedComponentPackedRows {I V : Type*} [DecidableEq V]
    {paths : I → List V} {k L : ℕ} {i : MarkedComponentRow paths k L} {v : V} :
    v ∈ markedComponentPackedRows paths k L i ↔
      ∃ h : v ∈ (paths i.fst).toFinset,
        packedComponentIndex (markedRowGroupGraph paths k i.fst) L ⟨v,h⟩ = i.snd := by
  classical
  simp only [markedComponentPackedRows, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp h.choose,h⟩⟩

private theorem markedComponentPackedRows_parent_injective {I V : Type*} [DecidableEq V]
    {paths : I → List V} {k L : ℕ} {i j : MarkedComponentRow paths k L} {v : V}
    (one : v ∈ markedComponentPackedRows paths k L i)
    (two : v ∈ markedComponentPackedRows paths k L j) (same : i.fst = j.fst) : i = j := by
  obtain ⟨i,q⟩ := i
  obtain ⟨j,r⟩ := j
  change i = j at same
  subst j
  obtain ⟨h,tagQ⟩ := mem_markedComponentPackedRows.mp one
  obtain ⟨_,tagR⟩ := mem_markedComponentPackedRows.mp two
  exact congrArg (Sigma.mk i) (tagQ.symm.trans tagR)

theorem markedComponentPackedRows_length_of_local_room {I V : Type*} [DecidableEq V]
    {paths : I → List V} {k L b : ℕ} (simple : ∀ i, (paths i).Nodup) (fit : b ≤ L)
    (room : ∀ i, (paths i).toFinset.card ≤ L ∨
      ∀ c, (packingComponentVertices (markedRowGroupGraph paths k i) c).card ≤ b)
    (i : MarkedComponentRow paths k L) :
    (markedComponentPackedRows paths k L i).length ≤ L := by
  let G := markedRowGroupGraph paths k i.fst
  let bin := (packedComponentBins G L)[i.snd]
  have onBin : bin ∈ packedComponentBins G L := List.getElem_mem i.snd.isLt
  have contained : (markedComponentPackedRows paths k L i).toFinset ⊆
      (bin.map Subtype.val).toFinset := by
    intro v on
    obtain ⟨h,tag⟩ := mem_markedComponentPackedRows.mp (List.mem_toFinset.mp on)
    have member : (⟨v,h⟩ : (paths i.fst).toFinset) ∈ bin := by
      change _ ∈ (packedComponentBins G L).get i.snd
      rw [← tag]
      exact packedComponentIndex_mem G L ⟨v,h⟩
    exact List.mem_toFinset.mpr (List.mem_map_of_mem member)
  rw [← List.toFinset_card_of_nodup
    ((markedComponentPackedRows_sublist paths k L i).nodup (simple i.fst))]
  exact (card_le_card contained).trans <|
    (List.toFinset_card_le _).trans (by simpa only [List.length_map] using
      (packedComponentBins_width_and_count_of_local_room G fit (by simpa only [Fintype.card_coe] using room i.fst)).1 _ onBin)

theorem markedComponentPackedRows_length {I V : Type*} [DecidableEq V]
    {paths : I → List V} {k L b : ℕ} (simple : ∀ i, (paths i).Nodup) (fit : b ≤ L)
    (room : ∀ i c, (packingComponentVertices (markedRowGroupGraph paths k i) c).card ≤ b)
    (i : MarkedComponentRow paths k L) :
    (markedComponentPackedRows paths k L i).length ≤ L :=
  markedComponentPackedRows_length_of_local_room simple fit (fun i => Or.inr (room i)) i

theorem markedComponentPackedRows_degree {I V : Type*} [Fintype I] [DecidableEq V]
    (paths : I → List V) (k L : ℕ) (v : V) :
    (occurrences (fun i => (markedComponentPackedRows paths k L i).toFinset) v).card ≤
      (occurrences (fun i => (paths i).toFinset) v).card := by
  let marks := fun i => (markedComponentPackedRows paths k L i).toFinset
  have occurs {i} (on : i ∈ occurrences marks v) : v ∈ markedComponentPackedRows paths k L i :=
    List.mem_toFinset.mp ((mem_occurrences (marks := marks)).mp on)
  apply card_le_card_of_injOn (fun i : MarkedComponentRow paths k L => i.fst)
  · intro i on
    exact mem_occurrences.mpr (List.mem_toFinset.mpr
      ((markedComponentPackedRows_sublist paths k L i).subset (occurs on)))
  · intro i one j two same
    exact markedComponentPackedRows_parent_injective (occurs one) (occurs two) same

theorem markedComponentPackedRows_admissible {I V : Type*} [LinearOrder I] [DecidableEq V]
    {paths : I → List V} {k L : ℕ} {half : Bool}
    (simple : ∀ i, (paths i).Nodup) (allowed : localOrderAdmissible half k paths) :
    localOrderAdmissible half k (markedComponentPackedRows paths k L) := by
  let pieces := markedComponentPackedRows paths k L
  let parent : MarkedComponentRow paths k L → I := Sigma.fst
  have sub (i) := markedComponentPackedRows_sublist paths k L i
  have members {i x} (on : x ∈ pieces i) : x ∈ paths (parent i) := (sub i).subset on
  have unique {i j x y} (one : x ∈ pieces i) (two : y ∈ pieces j)
      (row : parent i = parent j) (vertex : x = y) : i = j ∧ x = y :=
    ⟨markedComponentPackedRows_parent_injective one (vertex.symm ▸ two) row,vertex⟩
  have mono : Monotone parent := by
    intro i j h
    rcases Sigma.Lex.le_def.mp h with hlt | ⟨eq,_⟩
    · exact hlt.le
    · exact eq.le
  apply localOrderAdmissible_of_marked_cycle_pair_projection allowed parent id
    mono (fun {_ _} => members) (fun {_ _ _ _} => unique)
  · intro i x y step
    exact listBefore_of_sublist (paths := fun j : MarkedComponentRow paths k L => paths (parent j))
      (simple (parent i)) (sub i) step
  · rintro (⟨i,q⟩|x) (⟨j,r⟩|y) a b root aEdge bEdge pair
    · have same : i = j := Sum.inl.inj root
      subst j
      cases a with
      | inl a => exact aEdge.elim
      | inr a =>
        cases b with
        | inl b => exact bEdge.elim
        | inr b =>
          obtain ⟨ha,tagA⟩ := mem_markedComponentPackedRows.mp aEdge
          obtain ⟨hb,tagB⟩ := mem_markedComponentPackedRows.mp bEdge
          let G := markedRowGroupGraph paths k i
          let left : (paths i).toFinset := ⟨a,ha⟩
          let right : (paths i).toFinset := ⟨b,hb⟩
          have sameComp : G.connectedComponentMk left = G.connectedComponentMk right := by
            by_cases eq : left = right
            · exact congrArg G.connectedComponentMk eq
            · exact ConnectedComponent.connectedComponentMk_eq_of_adj (G := G) ⟨eq,pair⟩
          have tags : q = r := tagA.symm.trans
            ((packedComponentIndex_eq_of_component_eq G L sameComp).trans tagB)
          exact congrArg (fun z => Sum.inl (⟨i,z⟩ : MarkedComponentRow paths k L)) tags
    · cases root
    · cases root
    · exact congrArg Sum.inr (Sum.inr.inj root)

/-- All occurrences of the parent row survive in exactly one bin. -/
theorem markedComponentPackedRows_mass {I V : Type*} [Fintype I] [DecidableEq V]
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup) (k L : ℕ) :
    (∑ i, (markedComponentPackedRows paths k L i).length) = ∑ i, (paths i).length := by
  classical
  have rowMass (i : I) :
      (∑ q : Fin (packedComponentBins (markedRowGroupGraph paths k i) L).length,
        (markedComponentPackedRows paths k L ⟨i,q⟩).length) = (paths i).length := by
    let block := packedComponentIndex (markedRowGroupGraph paths k i) L
    let embed : ((paths i).toFinset) ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
    have fiber (q) :
        (univ.filter fun a => block a = q).map embed =
          (markedComponentPackedRows paths k L ⟨i,q⟩).toFinset := by
      ext v
      constructor
      · intro h
        obtain ⟨a,present,rfl⟩ := mem_map.mp h
        exact List.mem_toFinset.mpr (mem_markedComponentPackedRows.mpr
          ⟨a.property,(mem_filter.mp present).2⟩)
      · intro h
        obtain ⟨seen,assigned⟩ := mem_markedComponentPackedRows.mp (List.mem_toFinset.mp h)
        exact mem_map.mpr ⟨⟨v,seen⟩,mem_filter.mpr ⟨mem_univ _,assigned⟩,rfl⟩
    calc
      _ = ∑ q, (univ.filter fun a => block a = q).card := by
        apply sum_congr rfl
        intro q _
        rw [← List.toFinset_card_of_nodup
          ((markedComponentPackedRows_sublist paths k L ⟨i,q⟩).nodup (simple i)),
          ← fiber q, card_map]
      _ = (paths i).toFinset.card := by
        simpa only [filter_true_of_mem (fun _ _ => mem_univ _), card_univ, Fintype.card_coe] using
          sum_card_fiberwise_eq_card_filter univ univ block
      _ = _ := List.toFinset_card_of_nodup (simple i)
  rw [← Equiv.sum_comp (toLex : (Σ i : I, Fin (packedComponentBins
    (markedRowGroupGraph paths k i) L).length) ≃ MarkedComponentRow paths k L),Fintype.sum_sigma]
  exact sum_congr rfl (fun i _ => rowMass i)

private theorem sum_component_bin_bounds {I : Type*} [Fintype I] {A : I → Type*}
    [∀ i, Fintype (A i)] (graphs : ∀ i, SimpleGraph (A i))
    {W b : ℕ} (fit : b ≤ W)
    (room : ∀ i, Fintype.card (A i) ≤ W ∨
      ∀ c, (packingComponentVertices (graphs i) c).card ≤ b) :
    (∑ i, (packedComponentBins (graphs i) W).length) ≤ Fintype.card I +
      (∑ i, Fintype.card (A i))/(W-b+1) := by
  let C := W-b+1
  have CPos : 0 < C := by dsimp [C]; omega
  have split :
      (∑ i, Fintype.card (A i)/C) ≤ (∑ i, Fintype.card (A i))/C := by
    apply (Nat.le_div_iff_mul_le CPos).mpr
    rw [sum_mul]
    exact sum_le_sum (fun i _ => Nat.div_mul_le_self (Fintype.card (A i)) C)
  calc
    _ ≤ ∑ i, (1 + Fintype.card (A i)/C) :=
      sum_le_sum (fun i _ => (packedComponentBins_width_and_count_of_local_room (graphs i) fit (room i)).2)
    _ = Fintype.card I + (∑ i, Fintype.card (A i)/C) := by simp [sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_left split _

/-- Count the actual copies at an arbitrary width and component bound. -/
theorem markedComponentCopiedPaths_count_of_local_room {n p k D b : ℕ}
    {paths : Fin p → List (Fin n)}
    (simple : ∀ i, (paths i).Nodup) (fit : b ≤ D)
    (room : ∀ v, (occurrences (fun i => (paths i).toFinset) v).card ≤ D ∨
      ∀ c, (packingComponentVertices (markedDegreeGroupGraph paths k v) c).card ≤ b) :
    Fintype.card (MarkedComponentVertex paths k D) ≤ n + (∑ i, (paths i).length)/(D-b+1) := by
  have marks : (∑ v, (occurrences (fun i => (paths i).toFinset) v).card) = ∑ i, (paths i).length := by
    rw [sum_occurrences]
    simp only [List.toFinset_card_of_nodup (simple _)]
  have caps := sum_component_bin_bounds (markedDegreeGroupGraph paths k) fit
    (fun i => by simpa only [Fintype.card_coe] using room i)
  rw [Fintype.card_lex, Fintype.card_sigma]
  simpa only [Fintype.card_fin, Fintype.card_coe, marks] using caps

/-- The vertex copy alphabet fits the one-third allowance when each vertex fits
in one bin or its marked components fit in one quarter of that width. -/
theorem markedComponentCopiedPaths_budget_of_local_room {n p k M : ℕ} {paths : Fin p → List (Fin n)}
    (simple : ∀ i, (paths i).Nodup) (hn : 0 < n)
    (upper : (∑ i, (paths i).length) ≤ M)
    (room : ∀ v, (occurrences (fun i => (paths i).toFinset) v).card ≤ 4*M/n ∨
      ∀ c, (packingComponentVertices (markedDegreeGroupGraph paths k v) c).card ≤ (4*M/n)/4) :
    3 * Fintype.card (MarkedComponentVertex paths k (4*M/n)) ≤ 4*n := by
  let D := 4*M/n
  let b := D/4
  have caps := markedComponentCopiedPaths_count_of_local_room simple (Nat.div_le_self D 4) room
  have upperDiv := Nat.div_le_div_right (c := D-b+1) upper
  have floor := protected_group_floor_budget (M := M) (bound := b) hn (Nat.mul_comm _ _ ▸ Nat.div_mul_le_self D 4)
  change 3*(M/(D-b+1)) ≤ n at floor
  change Fintype.card (MarkedComponentVertex paths k D) ≤
    n + (∑ i, (paths i).length)/(D-b+1) at caps
  change 3 * Fintype.card (MarkedComponentVertex paths k D) ≤ 4*n
  omega

theorem markedComponentCopiedPaths_budget_of_mass {n p k M : ℕ} {paths : Fin p → List (Fin n)}
    (simple : ∀ i, (paths i).Nodup) (hn : 0 < n)
    (upper : (∑ i, (paths i).length) ≤ M)
    (room : ∀ v c, (packingComponentVertices (markedDegreeGroupGraph paths k v) c).card ≤ (4*M/n)/4) :
    3 * Fintype.card (MarkedComponentVertex paths k (4*M/n)) ≤ 4*n :=
  markedComponentCopiedPaths_budget_of_local_room simple hn upper (fun v => Or.inr (room v))

theorem markedComponentCopiedPaths_budget {n p k : ℕ} {paths : Fin p → List (Fin n)}
    (simple : ∀ i, (paths i).Nodup) (hn : 0 < n)
    (room : let M := ∑ i, (paths i).length
      ∀ v c, (packingComponentVertices (markedDegreeGroupGraph paths k v) c).card ≤ (4*M/n)/4) :
    let M := ∑ i, (paths i).length
    3 * Fintype.card (MarkedComponentVertex paths k (4*M/n)) ≤ 4*n :=
  markedComponentCopiedPaths_budget_of_mass simple hn le_rfl room

/-- Count the actual pieces at an arbitrary width and component bound. -/
theorem markedComponentPackedRows_count_of_local_room {p k L b : ℕ} {V : Type*}
    [DecidableEq V] {paths : Fin p → List V}
    (simple : ∀ i, (paths i).Nodup) (fit : b ≤ L)
    (room : ∀ i, (paths i).toFinset.card ≤ L ∨
      ∀ c, (packingComponentVertices (markedRowGroupGraph paths k i) c).card ≤ b) :
    Fintype.card (MarkedComponentRow paths k L) ≤ p + (∑ i, (paths i).length)/(L-b+1) := by
  have marks : (∑ i, (paths i).toFinset.card) = ∑ i, (paths i).length :=
    sum_congr rfl (fun i _ => List.toFinset_card_of_nodup (simple i))
  have caps := sum_component_bin_bounds (markedRowGroupGraph paths k) fit
    (fun i => by simpa only [Fintype.card_coe] using room i)
  rw [Fintype.card_lex, Fintype.card_sigma]
  simpa only [Fintype.card_fin, Fintype.card_coe, marks] using caps

/-- The row copy alphabet fits the one-third allowance at the original
length width when each row fits in one bin or its marked components fit in one quarter of that width. -/
theorem markedComponentPackedRows_budget_of_local_room {p k M : ℕ} {V : Type*} [DecidableEq V]
    {paths : Fin p → List V} (simple : ∀ i, (paths i).Nodup) (hp : 0 < p)
    (upper : (∑ i, (paths i).length) ≤ M)
    (room : ∀ i, (paths i).toFinset.card ≤ 4*M/p ∨
      ∀ c, (packingComponentVertices (markedRowGroupGraph paths k i) c).card ≤ (4*M/p)/4) :
    3 * Fintype.card (MarkedComponentRow paths k (4*M/p)) ≤ 4*p := by
  let L := 4*M/p
  let b := L/4
  have caps := markedComponentPackedRows_count_of_local_room simple (Nat.div_le_self L 4) room
  have upperDiv := Nat.div_le_div_right (c := L-b+1) upper
  have floor := protected_group_floor_budget (M := M) (bound := b) hp (Nat.mul_comm _ _ ▸ Nat.div_mul_le_self L 4)
  change 3*(M/(L-b+1)) ≤ p at floor
  change Fintype.card (MarkedComponentRow paths k L) ≤
    p + (∑ i, (paths i).length)/(L-b+1) at caps
  change 3 * Fintype.card (MarkedComponentRow paths k L) ≤ 4*p
  omega

theorem markedComponentPackedRows_budget {p k M : ℕ} {V : Type*} [DecidableEq V]
    {paths : Fin p → List V} (simple : ∀ i, (paths i).Nodup) (hp : 0 < p)
    (upper : (∑ i, (paths i).length) ≤ M)
    (room : ∀ i c, (packingComponentVertices (markedRowGroupGraph paths k i) c).card ≤ (4*M/p)/4) :
    3 * Fintype.card (MarkedComponentRow paths k (4*M/p)) ≤ 4*p :=
  markedComponentPackedRows_budget_of_local_room simple hp upper (fun i => Or.inr (room i))

/-- Apply component packing to retained paths at the reference widths
and use the retained mass condition of frozen trimming. -/
theorem regularization_list_frozen_of_local_marked_component_room_of_mass {n p k M retention : ℕ} {half : Bool}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (upper : (∑ i, (paths i).length) ≤ M)
    (lower : 8*(retention+2)*M ≤ 9*retention*(∑ i, (paths i).length))
    (degreeRoom : ∀ v, (occurrences (fun i => (paths i).toFinset) v).card ≤ 4*M/n ∨
      ∀ c, (packingComponentVertices (markedDegreeGroupGraph paths k v) c).card ≤ (4*M/n)/4)
    (rowRoom : let copied := markedComponentCopiedPaths paths k (4*M/n)
      ∀ i, (copied i).toFinset.card ≤ 4*M/p ∨
        ∀ c, (packingComponentVertices (markedRowGroupGraph copied k i) c).card ≤ (4*M/p)/4) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let D := 4*M/n
  let L := 4*M/p
  let copied := markedComponentCopiedPaths paths k D
  let pieces := markedComponentPackedRows copied k L
  have lengths (i : Fin p) : (copied i).length = (paths i).length := by
    simpa only [List.length_map] using congrArg List.length (markedComponentCopiedPaths_project paths k D i)
  have copiedMass : (∑ i, (copied i).length) = ∑ i, (paths i).length := sum_congr rfl (fun i _ => lengths i)
  have copiedSimple (i : Fin p) : (copied i).Nodup :=
    List.Nodup.of_map (fun v => v.fst) ((markedComponentCopiedPaths_project paths k D i).symm ▸ simple i)
  have pieceSimple (i) : (pieces i).Nodup :=
    (markedComponentPackedRows_sublist copied k L i).nodup (copiedSimple i.fst)
  have pieceFree := markedComponentPackedRows_admissible (L := L) copiedSimple
    (markedComponentCopiedPaths_admissible (D := D) simple allowed)
  have pieceDegree v : (occurrences (fun i => (pieces i).toFinset) v).card ≤ D :=
    (markedComponentPackedRows_degree copied k L v).trans
      (markedComponentCopiedPaths_degree_of_local_room (Nat.div_le_self D 4) degreeRoom v)
  have pieceMass := (markedComponentPackedRows_mass copied copiedSimple k L).trans copiedMass
  exact regularization_list_frozen_after_caps_with_room_of_mass pieces pieceSimple pieceFree hn hp dense long
    (markedComponentCopiedPaths_budget_of_local_room simple hn upper degreeRoom)
    (markedComponentPackedRows_budget_of_local_room copiedSimple hp (copiedMass.trans_le upper) rowRoom)
    (markedComponentPackedRows_length_of_local_room copiedSimple (Nat.div_le_self L 4) rowRoom) pieceDegree
    (pieceMass.trans_le upper) (pieceMass ▸ lower)

theorem regularization_list_frozen_of_small_marked_components_of_mass {n p k M retention : ℕ} {half : Bool}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (upper : (∑ i, (paths i).length) ≤ M)
    (lower : 8*(retention+2)*M ≤ 9*retention*(∑ i, (paths i).length))
    (degreeRoom : ∀ v c, (packingComponentVertices (markedDegreeGroupGraph paths k v) c).card ≤ (4*M/n)/4)
    (rowRoom : let copied := markedComponentCopiedPaths paths k (4*M/n)
      ∀ i c, (packingComponentVertices (markedRowGroupGraph copied k i) c).card ≤ (4*M/p)/4) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_of_local_marked_component_room_of_mass paths simple allowed hn hp dense long
    upper lower (fun v => Or.inr (degreeRoom v)) (fun i => Or.inr (rowRoom i))

/-- Component packing at the original widths yields both budgets,
all four original-average caps and retention of at least one sixteenth
of the mass when each component fits a quarter-width bin. -/
theorem regularization_list_frozen_of_small_marked_components {n p k : ℕ} {half : Bool}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (degreeRoom : let M := ∑ i, (paths i).length
      ∀ v c, (packingComponentVertices (markedDegreeGroupGraph paths k v) c).card ≤ (4*M/n)/4)
    (rowRoom : let M := ∑ i, (paths i).length
      let copied := markedComponentCopiedPaths paths k (4*M/n)
      ∀ i c, (packingComponentVertices (markedRowGroupGraph copied k i) c).card ≤ (4*M/p)/4) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 16*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_of_small_marked_components_of_mass paths simple allowed
    hn hp dense long le_rfl (by omega) degreeRoom rowRoom

/-- A rowwise projection recovering simple original rows gives an
injective homomorphism on each local marked row graph. -/
theorem exists_projectedMarkedRowGraph_injective_hom {I V W : Type*} [DecidableEq V] [DecidableEq W]
    {paths : I → List V} {copied : I → List W} (project : W → V)
    (simple : ∀ i, (paths i).Nodup) (shape : ∀ i, (copied i).map project = paths i)
    (k : ℕ) (i : I) :
    ∃ f : markedRowGroupGraph copied k i →g markedRowGroupGraph paths k i, Function.Injective f := by
  have members {j x} (on : x ∈ copied j) : project x ∈ paths j := by
    rw [← shape j]
    exact List.mem_map_of_mem on
  let hom : pathIncidenceGraph copied →g pathIncidenceGraph paths :=
    pathIncidenceGraph_hom id project (fun {_ _} => members)
  have edgeInj : Set.InjOn (Sym2.map hom) (pathIncidenceGraph copied).edgeSet := by
    refine pathIncidenceGraph_hom_edge_injective id project (fun {_ _} => members) ?_
    intro a b x y one two same eq
    change a = b at same
    subst b
    exact ⟨rfl,List.inj_on_of_nodup_map ((shape a).symm ▸ simple a) one two eq⟩
  let toOld (v : (copied i).toFinset) : (paths i).toFinset :=
    ⟨project v.val,List.mem_toFinset.mpr (members (List.mem_toFinset.mp v.property))⟩
  have inj : Function.Injective toOld := by
    intro x y equal
    apply Subtype.ext
    exact List.inj_on_of_nodup_map ((shape i).symm ▸ simple i)
      (List.mem_toFinset.mp x.property) (List.mem_toFinset.mp y.property) (congrArg Subtype.val equal)
  let rowHom : markedRowGroupGraph copied k i →g markedRowGroupGraph paths k i :=
    { toFun := toOld
      map_rel' := fun h => ⟨fun eq => h.1 (inj eq),h.2.map_incident_of_edge_injective_hom hom edgeInj⟩ }
  exact ⟨rowHom, inj⟩

/-- The marked row component bounds transfer across any rowwise
projection which recovers the original simple rows. -/
theorem projectedMarkedRowComponent_card_le {I V W : Type*} [DecidableEq V] [DecidableEq W]
    {paths : I → List V} {copied : I → List W} (project : W → V)
    (simple : ∀ i, (paths i).Nodup) (shape : ∀ i, (copied i).map project = paths i)
    (k : ℕ) (i : I) (c : (markedRowGroupGraph copied k i).ConnectedComponent) :
    ∃ d : (markedRowGroupGraph paths k i).ConnectedComponent,
      (packingComponentVertices (markedRowGroupGraph copied k i) c).card ≤
        (packingComponentVertices (markedRowGroupGraph paths k i) d).card := by
  obtain ⟨f, inj⟩ := exists_projectedMarkedRowGraph_injective_hom project simple shape k i
  refine ⟨c.map f,card_le_card_of_injOn f ?_ (fun _ _ _ _ eq => inj eq)⟩
  intro x on
  have eq := congrArg (ConnectedComponent.map f) (mem_packingComponentVertices.mp on)
  exact mem_packingComponentVertices.mpr (by simpa only [ConnectedComponent.map_mk] using eq)

/-- A component of a degree-copied row's marked graph injects into
a component of the original row's marked graph. -/
theorem markedComponentCopiedPaths_row_component_card_le {n p : ℕ}
    {paths : Fin p → List (Fin n)} (simple : ∀ i, (paths i).Nodup)
    (k D : ℕ) (i : Fin p)
    (c : (markedRowGroupGraph (markedComponentCopiedPaths paths k D) k i).ConnectedComponent) :
    ∃ d : (markedRowGroupGraph paths k i).ConnectedComponent,
      (packingComponentVertices (markedRowGroupGraph (markedComponentCopiedPaths paths k D) k i) c).card ≤
        (packingComponentVertices (markedRowGroupGraph paths k i) d).card :=
  projectedMarkedRowComponent_card_le (fun v => v.fst) simple
    (markedComponentCopiedPaths_project paths k D) k i c

/-- A rowwise projection recovering simple input preserves its
occupancy and can only shrink each copied marked component. -/
theorem projectedMarkedRowRoom {I V W : Type*} [DecidableEq V] [DecidableEq W]
    {paths : I → List V} {copied : I → List W} (project : W → V)
    (simple : ∀ i, (paths i).Nodup) (shape : ∀ i, (copied i).map project = paths i)
    {k L b : ℕ} (room : ∀ i, (paths i).toFinset.card ≤ L ∨
      ∀ c, (packingComponentVertices (markedRowGroupGraph paths k i) c).card ≤ b) :
    ∀ i, (copied i).toFinset.card ≤ L ∨
      ∀ c, (packingComponentVertices (markedRowGroupGraph copied k i) c).card ≤ b := by
  intro i
  rcases room i with fits | small
  · left
    have copiedSimple := List.Nodup.of_map project ((shape i).symm ▸ simple i)
    have lengths : (copied i).length = (paths i).length := by
      simpa only [List.length_map] using congrArg List.length (shape i)
    rwa [List.toFinset_card_of_nodup copiedSimple, lengths, ← List.toFinset_card_of_nodup (simple i)]
  · right
    intro c
    obtain ⟨d, bound⟩ := projectedMarkedRowComponent_card_le project simple shape k i c
    exact bound.trans (small d)

/-- Degree copying preserves row occupancy and can only shrink
marked components in each row. -/
theorem markedComponentCopiedPaths_row_room {n p k D L b : ℕ}
    {paths : Fin p → List (Fin n)} (simple : ∀ i, (paths i).Nodup)
    (room : ∀ i, (paths i).toFinset.card ≤ L ∨
      ∀ c, (packingComponentVertices (markedRowGroupGraph paths k i) c).card ≤ b) :
    let copied := markedComponentCopiedPaths paths k D
    ∀ i, (copied i).toFinset.card ≤ L ∨
      ∀ c, (packingComponentVertices (markedRowGroupGraph copied k i) c).card ≤ b :=
  projectedMarkedRowRoom (fun v => v.fst) simple
    (markedComponentCopiedPaths_project paths k D) room

/-- Both component bounds can be imposed on the retained paths before
copying, with widths determined by the reference mass. -/
theorem regularization_list_frozen_of_local_original_marked_component_room_of_mass
    {n p k M retention : ℕ} {half : Bool} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (allowed : localOrderAdmissible half k paths)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (upper : (∑ i, (paths i).length) ≤ M)
    (lower : 8*(retention+2)*M ≤ 9*retention*(∑ i, (paths i).length))
    (degreeRoom : ∀ v, (occurrences (fun i => (paths i).toFinset) v).card ≤ 4*M/n ∨
      ∀ c, (packingComponentVertices (markedDegreeGroupGraph paths k v) c).card ≤ (4*M/n)/4)
    (rowRoom : ∀ i, (paths i).toFinset.card ≤ 4*M/p ∨
      ∀ c, (packingComponentVertices (markedRowGroupGraph paths k i) c).card ≤ (4*M/p)/4) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  refine regularization_list_frozen_of_local_marked_component_room_of_mass paths simple allowed
    hn hp dense long upper lower degreeRoom ?_
  exact markedComponentCopiedPaths_row_room simple rowRoom

theorem regularization_list_frozen_of_small_original_marked_components_of_mass
    {n p k M retention : ℕ} {half : Bool} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (allowed : localOrderAdmissible half k paths)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (upper : (∑ i, (paths i).length) ≤ M)
    (lower : 8*(retention+2)*M ≤ 9*retention*(∑ i, (paths i).length))
    (degreeRoom : ∀ v c, (packingComponentVertices (markedDegreeGroupGraph paths k v) c).card ≤ (4*M/n)/4)
    (rowRoom : ∀ i c, (packingComponentVertices (markedRowGroupGraph paths k i) c).card ≤ (4*M/p)/4) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_of_local_original_marked_component_room_of_mass paths simple allowed
    hn hp dense long upper lower (fun v => Or.inr (degreeRoom v)) (fun i => Or.inr (rowRoom i))

/-- Both quarter-width component tests may be imposed in the
original incidence graph. -/
theorem regularization_list_frozen_of_small_original_marked_components
    {n p k : ℕ} {half : Bool} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (allowed : localOrderAdmissible half k paths)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (degreeRoom : let M := ∑ i, (paths i).length
      ∀ v c, (packingComponentVertices (markedDegreeGroupGraph paths k v) c).card ≤ (4*M/n)/4)
    (rowRoom : let M := ∑ i, (paths i).length
      ∀ i c, (packingComponentVertices (markedRowGroupGraph paths k i) c).card ≤ (4*M/p)/4) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 16*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  refine regularization_list_frozen_of_small_marked_components paths simple allowed hn hp dense long degreeRoom ?_
  intro M copied i c
  obtain ⟨d,bound⟩ := markedComponentCopiedPaths_row_component_card_le simple k (4*M/n) i c
  exact bound.trans (rowRoom i d)

/-- Distinct nonempty inputs at cutoffs of at least two also admit
distinct nonempty witnesses under both original component tests. -/
theorem regularization_literal_frozen_of_small_marked_components
    {n p k : ℕ} {half : Bool} (paths : Fin p → List (Fin n))
    (distinct : Function.Injective paths) (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (two : 2 ≤ k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (degreeRoom : let M := ∑ i, (paths i).length
      ∀ v c, (packingComponentVertices (markedDegreeGroupGraph paths k v) c).card ≤ (4*M/n)/4)
    (rowRoom : let M := ∑ i, (paths i).length
      ∀ i c, (packingComponentVertices (markedRowGroupGraph paths k i) c).card ≤ (4*M/p)/4) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      localOrderAdmissible half k clean ∧
      M ≤ 16*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,nonempty,simple,free,retained,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (retention := 16)
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) allowed two hn hp dense (by decide)
      (fun long => regularization_list_frozen_of_small_original_marked_components
        paths (fun i => (valid i).2) allowed hn hp dense long degreeRoom rowRoom)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨nonempty i,simple i⟩,free,retained,upper,caps⟩

end OnlineReachabilityPreservers
