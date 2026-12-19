import OnlineReachabilityPreservers.WindowStripLoss
import Mathlib.Data.Fintype.Order

/-! Number the used vertices only. Keep the order on path labels. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.WindowStrip
open Finset
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type} [LinearOrder I] [DecidableEq V] {b n : ℕ} {rows : I → List V}

structure Numbering (rows : I → List V) (b n : ℕ) where
  label : Fin b ≃o I
  vertex : Fin n ↪ V
  paths : Fin b → List (Fin n)
  undo : ∀ i, (paths i).map vertex = rows (label i)

namespace Numbering

theorem exists_for [Fintype I] (rows : I → List V) :
    ∃ n ≤ ∑ i, (rows i).length, Nonempty (Numbering rows (Fintype.card I) n) := by
  let s := univ.biUnion fun i => (rows i).toFinset
  let v : (↥s) ≃ Fin s.card := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  let f : Fin s.card ↪ V := v.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let e := Fintype.orderIsoFinOfCardEq I rfl
  have used (i : I) (x : {x // x ∈ rows i}) : x.val ∈ s :=
    mem_biUnion.mpr ⟨i,mem_univ _,List.mem_toFinset.mpr x.property⟩
  let a (i : Fin (Fintype.card I)) (x : {x // x ∈ rows (e i)}) := v ⟨x.val,used _ x⟩
  refine ⟨s.card,card_biUnion_le.trans (sum_le_sum fun _ _ => List.toFinset_card_le _),
    ⟨⟨e,f,fun i => (rows (e i)).attach.map (a i),?_⟩⟩⟩
  intro i
  simp [List.map_map,Function.comp_def,a,f]

variable (e : Numbering rows b n)
omit [DecidableEq V] in
theorem length (i : Fin b) : (e.paths i).length = (rows (e.label i)).length := by
  rw [← e.undo,List.length_map]

omit [DecidableEq V] in
theorem on {i : Fin b} {x : Fin n} : e.vertex x ∈ rows (e.label i) ↔ x ∈ e.paths i := by
  rw [← e.undo,List.mem_map]
  simp

omit [DecidableEq V] in
theorem lift {i : Fin b} {x : V} (h : x ∈ rows (e.label i)) :
    ∃ z ∈ e.paths i, e.vertex z = x := by
  rw [← e.undo] at h
  exact List.mem_map.mp h

omit [DecidableEq V] in
theorem simple (nd : ∀ i, (rows i).Nodup) (i : Fin b) : (e.paths i).Nodup :=
  List.Nodup.of_map _ (by rw [e.undo];exact nd _)

theorem rank (nd : ∀ i, (rows i).Nodup) {i : Fin b} {x : Fin n} (hx : x ∈ e.paths i) :
    (rows (e.label i)).idxOf (e.vertex x) = (e.paths i).idxOf x := by
  have le := List.idxOf_lt_length_of_mem hx
  have h := ((e.simple nd i).map e.vertex.injective).idxOf_getElem (i := (e.paths i).idxOf x) (by simpa using le)
  rw [← e.undo]
  simp only [List.getElem_map,List.getElem_idxOf le] at h
  exact h

theorem step (nd : ∀ i, (rows i).Nodup) {i : Fin b} {x y : Fin n} :
    Before rows (e.label i) (e.vertex x) (e.vertex y) ↔ Before e.paths i x y := by
  unfold SourceAudit.BeforeIn
  rw [e.on,e.on]
  apply and_congr_right
  intro hx
  apply and_congr_right
  intro hy
  rw [e.rank nd hx,e.rank nd hy]

end Numbering
end OnlineReachabilityPreservers.WindowStrip
