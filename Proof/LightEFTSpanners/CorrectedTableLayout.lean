import LightEFTSpanners.CorrectedForestMemory

/-! Compile the forest lists into the physical sequence of labeled
incidence and tree tables. The component label is built from the
actual canonical root. No equality test on components is executed. -/
namespace LightEFTSpanners.Raw.Binary
open Hosts StoredEdgeComponent StoredCanonicalComponents StoredDiscoveredHosts
open StoredVertexPairs StoredForestHosts
variable {n b p : ℕ}

def compileTables (b : ℕ) (es : Forests n p) : List (Index es × Tables n) :=
  (List.finRange p).flatMap fun i => (localTables b (es i)).map fun a =>
    (⟨i,(family es i).connectedComponentMk a.1⟩,a.2)

def tableModel (es : Forests n p) (j : Index es) : Tables n :=
  ⟨flags (incidence es j),flags (host es j)⟩

theorem tableModel_incidence (es : Forests n p) (j : Index es) (u v : Fin n) :
    get (tableModel es j).incidence u v = true ↔ j ∈ eligible es s(u,v) := by
  simp only [tableModel,flags,get_grid,decide_eq_true_eq,eligible,Finset.mem_filter,
    (finiteIndex es).complete,true_and]

theorem compileTables_eq (hb : 0 < b) (es : Forests n p) :
    compileTables b es = (StoredForestHosts.indices es).map (fun j => (j,tableModel es j)) := by
  rw [compileTables,StoredForestHosts.indices,List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  erw [localTables_eq hb,StoredCanonicalComponents.indices,List.map_map,List.map_map,List.map_map]
  apply List.map_congr_left
  intro r hr
  have hroot : root (es i) ((family es i).connectedComponentMk r) = r :=
    (mem_roots (es i) r).mp hr
  let j : Index es := ⟨i,(family es i).connectedComponentMk r⟩
  change (j,tableFor (es i) (vertices (es i) r)) = (j,tableModel es j)
  simp only [j,tableFor,tableModel,incidence,host,typedHost,hroot,fromPairs_eq]

def tableCharge (es : Forests n p) :=
  ((List.finRange p).map fun i => forestSlots n (es i).length+4).sum+1

theorem maskSlots_mono {l m : ℕ} (h : l ≤ m) : maskSlots n l ≤ maskSlots n m := by
  unfold maskSlots
  gcongr

theorem forestSlots_mono {l m : ℕ} (h : l ≤ m) : forestSlots n l ≤ forestSlots n m := by
  unfold forestSlots rootSlots maskSlots
  gcongr

theorem tableCharge_le (es : Forests n p) (l : ℕ) (hs : ∀ i, (es i).length ≤ l) :
    tableCharge es ≤ p*(forestSlots n l+4)+1 := by
  have h : ∀ is : List (Fin p),
      (is.map fun i => forestSlots n (es i).length+4).sum ≤ is.length*(forestSlots n l+4) := by
    intro is
    induction is with
    | nil => simp
    | cons i is ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add ih (Nat.add_le_add_right (forestSlots_mono (hs i)) _)
  unfold tableCharge
  apply Nat.add_le_add_right
  simpa only [List.length_finRange] using h (List.finRange p)

end LightEFTSpanners.Raw.Binary
