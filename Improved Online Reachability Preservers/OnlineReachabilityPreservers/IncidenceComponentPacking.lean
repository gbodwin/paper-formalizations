import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Ring

/-! Pack entire components into width-limited bins and bound the
copy budget by the occupancy of the completed bins. -/

namespace OnlineReachabilityPreservers

/-- Pack indivisible lists into consecutive bins of bounded total
length. Filling from the end leaves only the first bin potentially sparse. -/
def packIncidenceGroups {A : Type*} (width : ℕ) : List (List A) → List (List A)
  | [] => []
  | group :: rest =>
    match packIncidenceGroups width rest with
    | [] => [group]
    | bin :: bins =>
      if group.length + bin.length ≤ width then (group ++ bin) :: bins else group :: bin :: bins

theorem packIncidenceGroups_flatten {A : Type*} (width : ℕ) (groups : List (List A)) :
    (packIncidenceGroups width groups).flatten = groups.flatten := by
  induction groups with
  | nil => rfl
  | cons group rest ih =>
    unfold packIncidenceGroups
    cases packed : packIncidenceGroups width rest with
    | nil =>
      simpa only [packed,List.flatten_cons,List.flatten_nil,List.append_nil] using
        congrArg (group ++ ·) ih
    | cons bin bins =>
      by_cases fits : group.length + bin.length ≤ width
      · simpa only [packed,ite_eq_left fits,List.flatten_cons,List.append_assoc] using congrArg (group ++ ·) ih
      · simpa only [packed,ite_eq_right fits,List.flatten_cons] using congrArg (group ++ ·) ih

/-- Each bin has the prescribed capacity, and a completed bin has
length at least width minus the largest group plus one. -/
theorem packIncidenceGroups_widths {A : Type*} {width bound : ℕ} (groups : List (List A))
    (fit : bound ≤ width) (small : ∀ g ∈ groups, g.length ≤ bound) :
    (∀ b ∈ packIncidenceGroups width groups, b.length ≤ width) ∧
    (∀ b ∈ (packIncidenceGroups width groups).tail, width - bound + 1 ≤ b.length) := by
  induction groups with
  | nil => simp [packIncidenceGroups]
  | cons group rest ih =>
    have gFit := small group List.mem_cons_self
    have restFit : ∀ g ∈ rest, g.length ≤ bound := fun g on => small g (List.mem_cons_of_mem _ on)
    have bounds := ih restFit
    unfold packIncidenceGroups
    cases packed : packIncidenceGroups width rest with
    | nil => simpa using gFit.trans fit
    | cons bin bins =>
      have ⟨cap,room⟩ := packed ▸ bounds
      by_cases allowed : group.length + bin.length ≤ width
      · simp only [allowed,ite_true,List.mem_cons,List.tail_cons]
        exact ⟨fun b on => on.elim (fun eq => by subst b; simpa only [List.length_append] using allowed)
          (fun on => cap b (List.mem_cons_of_mem _ on)),room⟩
      · have big : width - bound + 1 ≤ bin.length := by omega
        simp only [allowed,ite_false,List.mem_cons,List.tail_cons]
        exact ⟨fun b on => on.elim (fun eq => eq ▸ gFit.trans fit) (fun on => cap b (List.mem_cons.mpr on)),
          fun b on => on.elim (fun eq => eq ▸ big) (room b)⟩

theorem packIncidenceGroups_count {A : Type*} {width bound : ℕ} (groups : List (List A))
    (fit : bound ≤ width) (small : ∀ g ∈ groups, g.length ≤ bound) :
    (packIncidenceGroups width groups).length ≤ 1 + groups.flatten.length / (width - bound + 1) := by
  let bins := packIncidenceGroups width groups
  let C := width - bound + 1
  have room : ∀ b ∈ bins.tail, C ≤ b.length := (packIncidenceGroups_widths groups fit small).2
  have estimate {xs : List (List A)} (large : ∀ b ∈ xs, C ≤ b.length) :
      xs.length * C ≤ xs.flatten.length := by
    induction xs with
    | nil => simp
    | cons v vs ih =>
      have current := large v List.mem_cons_self
      have rest := ih (fun b on => large b (List.mem_cons_of_mem _ on))
      simpa only [List.length_cons,Nat.add_mul,one_mul,List.flatten_cons,List.length_append,Nat.add_comm]
        using Nat.add_le_add rest current
  have lower := estimate room
  have mono : bins.tail.flatten.length ≤ bins.flatten.length := by
    cases bins <;> simp
  have q : bins.tail.length ≤ bins.flatten.length / C :=
    (Nat.le_div_iff_mul_le (by dsimp [C]; omega)).mpr (lower.trans mono)
  have len : bins.tail.length = bins.length - 1 := List.length_tail
  have massEq : bins.flatten.length = groups.flatten.length :=
    congrArg List.length (packIncidenceGroups_flatten width groups)
  rw [massEq] at q
  change bins.length ≤ 1 + groups.flatten.length / C
  omega

/-- An input group lies entirely in one of the packed bins. -/
theorem packIncidenceGroups_group_fits {A : Type*} (width : ℕ) (groups : List (List A))
    {g : List A} (on : g ∈ groups) :
    ∃ b ∈ packIncidenceGroups width groups, g.Sublist b := by
  induction groups with
  | nil => simp at on
  | cons group rest ih =>
    unfold packIncidenceGroups
    cases packed : packIncidenceGroups width rest with
    | nil =>
      rcases List.mem_cons.mp on with eq | tail
      · subst g
        exact ⟨group,List.mem_cons_self,List.Sublist.refl _⟩
      · obtain ⟨b,on,_⟩ := ih tail
        rw [packed] at on
        exact (List.not_mem_nil on).elim
    | cons bin bins =>
      by_cases allowed : group.length + bin.length ≤ width
      · simp only [ite_eq_left allowed]
        rcases List.mem_cons.mp on with eq | tail
        · subst g
          exact ⟨group ++ bin,List.mem_cons_self,List.sublist_append_left _ _⟩
        · obtain ⟨b,onB,sub⟩ := ih tail
          rw [packed] at onB
          rcases List.mem_cons.mp onB with eq | other
          · subst b
            exact ⟨group ++ bin,List.mem_cons_self,sub.trans (List.sublist_append_right _ _)⟩
          · exact ⟨b,List.mem_cons_of_mem _ other,sub⟩
      · simp only [ite_eq_right allowed]
        rcases List.mem_cons.mp on with eq | tail
        · subst g
          exact ⟨group,List.mem_cons_self,List.Sublist.refl _⟩
        · obtain ⟨b,onB,sub⟩ := ih tail
          rw [packed] at onB
          exact ⟨b,List.mem_cons_of_mem _ onB,sub⟩

/-- Groups no larger than a quarter of the original width permit the
same one-third budget allowance with the denser completed bins. -/
theorem protected_group_floor_budget {n M bound : ℕ} (hn : 0 < n)
    (small : 4*bound ≤ 4*M/n) :
    3*(M / (4*M/n - bound + 1)) ≤ n := by
  let width := 4*M/n
  let completed := width-bound+1
  have fit : bound ≤ width := by dsimp [width]; omega
  have positive : 0 < completed := by dsimp [completed]; omega
  have oneMore : 4*M < (width+1)*n := Nat.lt_mul_of_div_lt (show 4*M/n < width+1 by dsimp [width]; omega) hn
  have capacity : 3*(width+1) ≤ 4*completed := by
    dsimp [completed]
    omega
  have scaled : (3*M)*4 ≤ (completed*n)*4 := calc
    _ = 3*(4*M) := by ring
    _ ≤ 3*((width+1)*n) := Nat.mul_le_mul_left _ oneMore.le
    _ = (3*(width+1))*n := by ring
    _ ≤ (4*completed)*n := Nat.mul_le_mul_right _ capacity
    _ = _ := by ring
  have dense := Nat.le_of_mul_le_mul_right scaled (by decide : 0 < 4)
  apply Nat.le_of_mul_le_mul_right (c := completed) _ positive
  calc
    3*(M/completed)*completed = 3*((M/completed)*completed) := by ring
    _ ≤ 3*M := Nat.mul_le_mul_left 3 (Nat.div_mul_le_self _ _)
    _ ≤ n*completed := by simpa [Nat.mul_comm] using dense


open Finset SimpleGraph

noncomputable local instance {A : Type*} [Fintype A] (G : SimpleGraph A) :
    Fintype G.ConnectedComponent := by
  classical
  exact inferInstance

/-- The vertices of one component, viewed as a finite set. -/
noncomputable def packingComponentVertices {A : Type*} [Fintype A] (G : SimpleGraph A)
    (c : G.ConnectedComponent) : Finset A := by
  classical
  exact univ.filter fun a => G.connectedComponentMk a = c

theorem mem_packingComponentVertices {A : Type*} [Fintype A] {G : SimpleGraph A}
    {c : G.ConnectedComponent} {a : A} :
    a ∈ packingComponentVertices G c ↔ G.connectedComponentMk a = c := by
  classical
  simp only [packingComponentVertices, mem_filter, mem_univ, true_and]

/-- List the components before packing. The component order determines
the bins, and callers may retain their original row orders. -/
private noncomputable def packingComponentGroups {A : Type*} [Fintype A] (G : SimpleGraph A) :
    List (List A) :=
  (univ : Finset G.ConnectedComponent).toList.map fun c => (packingComponentVertices G c).toList

private theorem packingComponentGroups_flatten_nodup {A : Type*} [Fintype A] (G : SimpleGraph A) :
    (packingComponentGroups G).flatten.Nodup := by
  classical
  apply List.nodup_flatMap.mpr
  refine ⟨fun _ _ => nodup_toList _,?_⟩
  apply (nodup_toList (univ : Finset G.ConnectedComponent)).imp
  intro c d distinct
  exact List.disjoint_left.mpr fun a one two =>
    distinct ((mem_packingComponentVertices.mp (mem_toList.mp one)).symm.trans
      (mem_packingComponentVertices.mp (mem_toList.mp two)))

private theorem packingComponentGroups_mem {A : Type*} [Fintype A] (G : SimpleGraph A) (a : A) :
    a ∈ (packingComponentGroups G).flatten := by
  classical
  apply List.mem_flatten.mpr
  refine ⟨(packingComponentVertices G (G.connectedComponentMk a)).toList, ?_,?_⟩
  · exact List.mem_map.mpr ⟨_,mem_toList.mpr (mem_univ _),rfl⟩
  · exact mem_toList.mpr (mem_packingComponentVertices.mpr rfl)

private theorem packingComponentGroups_mass {A : Type*} [Fintype A] (G : SimpleGraph A) :
    (packingComponentGroups G).flatten.length = Fintype.card A := by
  classical
  have support : (packingComponentGroups G).flatten.toFinset = univ := by
    ext a
    exact ⟨fun _ => mem_univ _,fun _ => List.mem_toFinset.mpr (packingComponentGroups_mem G a)⟩
  rw [← List.toFinset_card_of_nodup (packingComponentGroups_flatten_nodup G),support,card_univ]

/-- Each entire connected component is allocated to one bin. -/
noncomputable def packedComponentBins {A : Type*} [Fintype A]
    (G : SimpleGraph A) (width : ℕ) : List (List A) :=
  packIncidenceGroups width (packingComponentGroups G)

theorem packedComponentBins_width_and_count {A : Type*} [Fintype A]
    (G : SimpleGraph A) {width bound : ℕ}
    (fit : bound ≤ width) (small : ∀ c, (packingComponentVertices G c).card ≤ bound) :
    (∀ b ∈ packedComponentBins G width, b.length ≤ width) ∧
      (packedComponentBins G width).length ≤ 1 + Fintype.card A / (width - bound + 1) := by
  have groupsSmall : ∀ b ∈ packingComponentGroups G, b.length ≤ bound := by
    intro b on
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp on
    simpa only [length_toList] using small c
  exact ⟨(packIncidenceGroups_widths _ fit groupsSmall).1,
    by simpa only [packedComponentBins, packingComponentGroups_mass] using
      packIncidenceGroups_count _ fit groupsSmall⟩

private theorem packedComponentBins_exists_index {A : Type*} [Fintype A] (G : SimpleGraph A)
    (width : ℕ) (a : A) :
    ∃ i : Fin (packedComponentBins G width).length, a ∈ (packedComponentBins G width)[i] := by
  have on : a ∈ (packedComponentBins G width).flatten := by
    rw [packedComponentBins, packIncidenceGroups_flatten]
    exact packingComponentGroups_mem G a
  obtain ⟨b,inBins,inBin⟩ := List.mem_flatten.mp on
  obtain ⟨i,fit,same⟩ := List.mem_iff_getElem.mp inBins
  exact ⟨⟨i,fit⟩,same.symm ▸ inBin⟩

/-- The unique bin containing a vertex. -/
noncomputable def packedComponentIndex {A : Type*} [Fintype A] (G : SimpleGraph A)
    (width : ℕ) (a : A) : Fin (packedComponentBins G width).length :=
  Classical.choose (packedComponentBins_exists_index G width a)

theorem packedComponentIndex_mem {A : Type*} [Fintype A] (G : SimpleGraph A)
    (width : ℕ) (a : A) :
    a ∈ (packedComponentBins G width)[packedComponentIndex G width a] :=
  Classical.choose_spec (packedComponentBins_exists_index G width a)

private theorem packedComponentIndex_unique {A : Type*} [Fintype A] (G : SimpleGraph A)
    (width : ℕ) {a : A} {i : Fin (packedComponentBins G width).length}
    (on : a ∈ (packedComponentBins G width)[i]) :
    packedComponentIndex G width a = i := by
  have whole : (packedComponentBins G width).flatten.Nodup := by
    rw [packedComponentBins,packIncidenceGroups_flatten]
    exact packingComponentGroups_flatten_nodup G
  have disjoint := (List.nodup_flatten.mp whole).2
  let j := packedComponentIndex G width a
  have jOn := packedComponentIndex_mem G width a
  rcases lt_trichotomy j.val i.val with ji | eq | ij
  · exact ((List.disjoint_left.mp (disjoint.rel_getElem_of_lt j.isLt i.isLt ji)) jOn on).elim
  · exact Fin.ext eq
  · exact ((List.disjoint_left.mp (disjoint.rel_getElem_of_lt i.isLt j.isLt ij)) on jOn).elim

theorem packedComponentIndex_eq_of_component_eq {A : Type*} [Fintype A] (G : SimpleGraph A)
    (width : ℕ) {a b : A} (same : G.connectedComponentMk a = G.connectedComponentMk b) :
    packedComponentIndex G width a = packedComponentIndex G width b := by
  let c := G.connectedComponentMk a
  let g := (packingComponentVertices G c).toList
  have group : g ∈ packingComponentGroups G :=
    List.mem_map.mpr ⟨c,mem_toList.mpr (mem_univ _),rfl⟩
  obtain ⟨bin,binIn,belongs⟩ := packIncidenceGroups_group_fits width _ group
  obtain ⟨j,fit,binAt⟩ := List.mem_iff_getElem.mp binIn
  let i : Fin (packedComponentBins G width).length := ⟨j,fit⟩
  have toBin {x : A} (h : G.connectedComponentMk x = c) :
      x ∈ (packedComponentBins G width)[i] :=
    binAt.symm ▸ belongs.subset (mem_toList.mpr (mem_packingComponentVertices.mpr h))
  exact (packedComponentIndex_unique G width (toBin rfl)).trans
    (packedComponentIndex_unique G width (toBin same.symm)).symm


/-- If all the groups fit together, greedy packing makes at most one bin. -/
theorem packIncidenceGroups_length_le_one_of_total_le {A : Type*}
    (width : ℕ) (groups : List (List A)) (fit : groups.flatten.length ≤ width) :
    (packIncidenceGroups width groups).length ≤ 1 := by
  induction groups with
  | nil => simp [packIncidenceGroups]
  | cons g rest ih =>
    have total : g.length + rest.flatten.length ≤ width := by simpa using fit
    have restFit : rest.flatten.length ≤ width := by omega
    have packedFit := ih restFit
    have mass := congrArg List.length (packIncidenceGroups_flatten width rest)
    unfold packIncidenceGroups
    cases packed : packIncidenceGroups width rest with
    | nil => simp
    | cons b bins =>
      rw [packed] at packedFit mass
      have binsEmpty : bins = [] := List.eq_nil_of_length_eq_zero (by simpa using packedFit)
      subst bins
      have size : b.length = rest.flatten.length := by simpa using mass
      simp [show g.length + b.length ≤ width from size ▸ total]

/-- A local graph can use the smaller component bound for the bin
count, or fit all its vertices in a single bin. -/
theorem packedComponentBins_width_and_count_of_local_room {A : Type*} [Fintype A]
    (G : SimpleGraph A) {width bound : ℕ} (fit : bound ≤ width)
    (room : Fintype.card A ≤ width ∨
      ∀ c, (packingComponentVertices G c).card ≤ bound) :
    (∀ b ∈ packedComponentBins G width, b.length ≤ width) ∧
      (packedComponentBins G width).length ≤ 1 + Fintype.card A / (width - bound + 1) := by
  rcases room with fitsAll | small
  · have total : (packingComponentGroups G).flatten.length ≤ width :=
      (packingComponentGroups_mass G).trans_le fitsAll
    refine ⟨?_, (packIncidenceGroups_length_le_one_of_total_le _ _ total).trans (Nat.le_add_right _ _)⟩
    intro bin member
    have sub := List.sublist_flatten_of_mem member
    exact sub.length_le.trans
      ((congrArg List.length (packIncidenceGroups_flatten width (packingComponentGroups G))).trans_le total)
  · exact packedComponentBins_width_and_count G fit small

/-- A completed component bin has full width up to the size of one indivisible group. -/
theorem packedComponentBin_profile {A : Type*} [Fintype A]
    (G : SimpleGraph A) {width bound : ℕ} (fit : bound ≤ width)
    (small : ∀ c, (packingComponentVertices G c).card ≤ bound)
    (i : Fin (packedComponentBins G width).length) :
    (packedComponentBins G width)[i].length ≤ width ∧
      (i.val ≠ 0 → width - bound + 1 ≤ (packedComponentBins G width)[i].length) := by
  have groupsSmall : ∀ group ∈ packingComponentGroups G, group.length ≤ bound := by
    intro group on
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp on
    simpa only [length_toList] using small c
  have profiles := packIncidenceGroups_widths (packingComponentGroups G) fit groupsSmall
  exact ⟨profiles.1 _ (List.getElem_mem i.isLt),
    fun later => profiles.2 _ (List.getElem_mem_tail _ later i.isLt)⟩

/-- Membership in the indexed component bin identifies the assigned bin. -/
theorem packedComponentIndex_eq_iff_mem {A : Type*} [Fintype A] (G : SimpleGraph A)
    (width : ℕ) (a : A) (i : Fin (packedComponentBins G width).length) :
    packedComponentIndex G width a = i ↔ a ∈ (packedComponentBins G width)[i] :=
  ⟨fun h => h ▸ packedComponentIndex_mem G width a,packedComponentIndex_unique G width⟩

theorem packedComponentBin_nodup {A : Type*} [Fintype A] (G : SimpleGraph A)
    (width : ℕ) (i : Fin (packedComponentBins G width).length) :
    ((packedComponentBins G width)[i]).Nodup := by
  have whole : (packedComponentBins G width).flatten.Nodup := by
    rw [packedComponentBins,packIncidenceGroups_flatten]
    exact packingComponentGroups_flatten_nodup G
  exact (List.sublist_flatten_of_mem (List.getElem_mem i.isLt)).nodup whole

end OnlineReachabilityPreservers
