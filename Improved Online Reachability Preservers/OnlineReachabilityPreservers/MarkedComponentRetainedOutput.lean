import OnlineReachabilityPreservers.MarkedComponentErasure
import OnlineReachabilityPreservers.MarkedComponentQuarterOutput

/-! Test marked component sizes on the retained input before selecting
and relabeling the output-average rectangle. -/

namespace OnlineReachabilityPreservers

open Finset SimpleGraph

/-- Embed local row marks along injective row and vertex maps. -/
private def quarterMarkedRowHom {a b n p : ℕ}
    {small : Fin b → List (Fin a)} {paths : Fin p → List (Fin n)}
    (parent : Fin b ↪ Fin p) (project : Fin a ↪ Fin n)
    (present : ∀ {i x}, x ∈ small i → project x ∈ paths (parent i))
    (k : ℕ) (i : Fin b) :
    markedRowGroupGraph small k i →g markedRowGroupGraph paths k (parent i) where
  toFun x := ⟨project x.val, List.mem_toFinset.mpr (present (List.mem_toFinset.mp x.property))⟩
  map_rel' h := by
    refine ⟨fun equal => h.1 (Subtype.ext (project.injective (congrArg Subtype.val equal))), ?_⟩
    let f := pathIncidenceGraph_hom parent project (fun {_ _} h => present h)
    exact h.2.map_of_injective_hom f (Sum.map_injective.mpr ⟨parent.injective, project.injective⟩)

/-- Embed local degree marks along injective row and vertex maps. -/
private def quarterMarkedDegreeHom {a b n p : ℕ}
    {small : Fin b → List (Fin a)} {paths : Fin p → List (Fin n)}
    (parent : Fin b ↪ Fin p) (project : Fin a ↪ Fin n)
    (present : ∀ {i x}, x ∈ small i → project x ∈ paths (parent i))
    (k : ℕ) (v : Fin a) :
    markedDegreeGroupGraph small k v →g markedDegreeGroupGraph paths k (project v) where
  toFun i := ⟨parent i.val, mem_occurrences.mpr
    (List.mem_toFinset.mpr (present (List.mem_toFinset.mp ((mem_occurrences (marks := fun j => (small j).toFinset)).mp i.property))))⟩
  map_rel' h := by
    refine ⟨fun equal => h.1 (Subtype.ext (parent.injective (congrArg Subtype.val equal))), ?_⟩
    let f := pathIncidenceGraph_hom parent project (fun {_ _} h => present h)
    exact h.2.map_of_injective_hom f (Sum.map_injective.mpr ⟨parent.injective, project.injective⟩)

private theorem packingComponentVertices_card_le_of_injective_hom {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq B] {G : SimpleGraph A} {H : SimpleGraph B}
    (f : G →g H) (inj : Function.Injective f) (c : G.ConnectedComponent) :
    (packingComponentVertices G c).card ≤
      (packingComponentVertices H (c.map f)).card := by
  simpa only [sdiff_empty] using
    packingComponentVertices_card_le_of_injective_hom_avoiding f inj ∅ (fun _ => by simp) c

/-- Check the retained supports at the lower bounds on the splitting
widths of mass-retaining quarter rectangles. -/
def markedComponentRetainedOutputRoom {n p : ℕ} (paths : Fin p → List (Fin n)) (k : ℕ) : Prop :=
  let K := ∑ i, (paths i).length
  markedComponentRoomAt paths k ((2*K/49)/n) ((2*K/49)/p)

/-- Ordinal relabeling does not change incidence mass. -/
theorem relabelListPathsFin_mass {I V : Type*} [LinearOrder I] [Fintype I]
    [LinearOrder V] [Fintype V] (paths : I → List V) :
    (∑ i, (relabelListPathsFin paths i).length) = ∑ i, (paths i).length := by
  let ordI : Fin (Fintype.card I) ≃o I := Fintype.orderIsoFinOfCardEq I rfl
  simp only [relabelListPathsFin, List.length_map]
  exact Equiv.sum_comp ordI.toEquiv (fun i => (paths i).length)

/-- An incidence rectangle inherits either local room test independently
when its actual splitting width is at least the reference width. -/
theorem markedComponentQuarterRoom_transport {n p k : ℕ}
    (paths : Fin p → List (Fin n)) (A : Finset (Fin n)) (B : Finset (Fin p)) :
    let quarter := restrictListPaths paths A B
    let small := relabelListPathsFin quarter
    let m := ∑ i : B, (quarter i).length
    (∀ D, D ≤ 2*m/n → markedDegreeRoomAt paths k D → markedDegreeRoomAt small k (2*m/n)) ∧
    (∀ L, L ≤ 2*m/p → markedRowRoomAt paths k L → markedRowRoomAt small k (2*m/p)) := by
  let quarter := restrictListPaths paths A B
  let small := relabelListPathsFin quarter
  let m := ∑ i : B, (quarter i).length
  let ordV : Fin (Fintype.card A) ≃o A := Fintype.orderIsoFinOfCardEq A rfl
  let ordI : Fin (Fintype.card B) ≃o B := Fintype.orderIsoFinOfCardEq B rfl
  let parent : Fin (Fintype.card B) ↪ Fin p :=
    ordI.toEquiv.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  let project : Fin (Fintype.card A) ↪ Fin n :=
    ordV.toEquiv.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have present {i x} (on : x ∈ small i) : project x ∈ paths (parent i) := by
    change x ∈ (quarter (ordI i)).map ordV.symm at on
    obtain ⟨y, hy, equal⟩ := List.mem_map.mp on
    have yEq : y = ordV x := by simpa only [OrderIso.apply_symm_apply] using congrArg ordV equal
    exact mem_restrictListPath.mp (yEq ▸ hy)
  constructor
  · intro D vWidth fit v
    let f := quarterMarkedDegreeHom parent project (fun {_ _} h => present h) k v
    have inj : Function.Injective f := fun _ _ e =>
      Subtype.ext (parent.injective (congrArg (fun x :
        occurrences (fun i => (paths i).toFinset) (project v) => x.val) e))
    rcases fit (project v) with smallDegree | smallComponent
    · left
      have count := Fintype.card_le_of_injective f inj
      simp only [Fintype.card_coe] at count
      exact (count.trans smallDegree).trans vWidth
    · right
      exact fun c => (packingComponentVertices_card_le_of_injective_hom f inj c).trans
        ((smallComponent (c.map f)).trans (Nat.div_le_div_right vWidth))
  · intro L rWidth fit i
    let f := quarterMarkedRowHom parent project (fun {_ _} h => present h) k i
    have inj : Function.Injective f := fun _ _ e =>
      Subtype.ext (project.injective (congrArg (fun x : (paths (parent i)).toFinset => x.val) e))
    rcases fit (parent i) with smallRow | smallComponent
    · left
      have count := Fintype.card_le_of_injective f inj
      simp only [Fintype.card_coe] at count
      exact (count.trans smallRow).trans rWidth
    · right
      exact fun c => (packingComponentVertices_card_le_of_injective_hom f inj c).trans
        ((smallComponent (c.map f)).trans (Nat.div_le_div_right rWidth))

/-- Restriction and ordinal relabeling transport the local room
condition along lower bounds for the actual splitting widths. -/
theorem markedComponentQuarterRoom_of_roomAt {n p k D L : ℕ}
    {paths : Fin p → List (Fin n)} (A : Finset (Fin n)) (B : Finset (Fin p))
    (fit : markedComponentRoomAt paths k D L)
    (vWidth : D ≤ 2*(∑ i : B, (restrictListPaths paths A B i).length)/n)
    (rWidth : L ≤ 2*(∑ i : B, (restrictListPaths paths A B i).length)/p) :
    markedComponentQuarterRoom (relabelListPathsFin (restrictListPaths paths A B)) k n p := by
  have transport := markedComponentQuarterRoom_transport (k := k) paths A B
  have equalMass := relabelListPathsFin_mass (restrictListPaths paths A B)
  unfold markedComponentQuarterRoom
  dsimp only
  rw [equalMass]
  exact ⟨transport.1 D vWidth fit.1, transport.2 L rWidth fit.2⟩

/-- Restriction and ordinal relabeling preserve the original
component bounds, and each eligible rectangle has sufficient width. -/
theorem markedComponentRectanglesRoom_of_retained_room {n p k : ℕ}
    {paths : Fin p → List (Fin n)} (fit : markedComponentRetainedOutputRoom paths k) :
    markedComponentRectanglesRoom paths k := by
  intro A B _ _ retained
  have threshold : (2*(∑ i, (paths i).length))/49 ≤
      2*(∑ i : B, (restrictListPaths paths A B i).length) := by omega
  exact markedComponentQuarterRoom_of_roomAt A B fit
    (Nat.div_le_div_right threshold) (Nat.div_le_div_right threshold)

/-- The indexed output caps follow from component room measured on
the supplied retained paths, before selecting a rectangle. -/
theorem regularization_list_output_average_of_retained_marked_component_room
    {n p k M : ℕ} {half : Bool} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (allowed : localOrderAdmissible half k paths)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (retained : M ≤ 2*(∑ i, (paths i).length)) (upper : (∑ i, (paths i).length) ≤ M)
    (room : 392*max n p < M → markedComponentRetainedOutputRoom paths k) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 1176*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean :=
  regularization_list_output_average_of_retained_quarter_marked_components
    paths simple allowed hn hp dense long retained upper
    (fun high => markedComponentRectanglesRoom_of_retained_room (room high))

/-- The same original-label component test yields the distinct nonempty
output for a supplied repair by sublists. -/
theorem regularization_literal_output_average_of_retained_marked_component_room
    {n p k : ℕ} {half : Bool} (paths kept : Fin p → List (Fin n))
    (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (two : 2 ≤ k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (sub : ∀ i, (kept i).Sublist (paths i))
    (retained : (∑ i, (paths i).length) ≤ 2*(∑ i, (kept i).length))
    (room : 392*max n p < (∑ i, (paths i).length) → markedComponentRetainedOutputRoom kept k) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      localOrderAdmissible half k clean ∧
      M ≤ 21168*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
        listOutputAverageCaps clean :=
  regularization_literal_output_average_of_retained_quarter_marked_components
    paths kept distinct valid allowed two hn hp dense sub retained
    (fun high => markedComponentRectanglesRoom_of_retained_room (room high))

end OnlineReachabilityPreservers
