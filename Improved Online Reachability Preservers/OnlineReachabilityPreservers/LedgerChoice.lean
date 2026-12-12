import OnlineReachabilityPreservers.LedgerView

/-! Choose continuation rows and external rows avoiding the particular
return, plus at most three incidences spoiling unique intersections. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Ledger
open Finset Fork
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows : Fin p → List (Fin n)} {i j : Fin p} {y z : Fin n}

theorem choose_rows {k : ℕ} (free : BridgeFree (Before rows) (k+5))
    (on : y ∈ rows i) (U : Finset (Fin p)) (big : D+h+3 ≤ U.card)
    (allOn : ∀ b ∈ U, y ∈ rows b) (B : Finset (Fin p)) (cost : B.card ≤ h) :
    ∃ g : Fin D ↪ Fin p, ∀ k, g k ∈ U ∧ g k ∉ B ∧ Single rows i (g k) y := by
  obtain ⟨E,small,ok⟩ := few free i on
  let A := U \ (B ∪ E)
  have size : D ≤ A.card := by
    have b : U.card ≤ A.card+(B ∪ E).card := card_le_card_sdiff_add_card
    have := card_union_le B E
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin D) (β := ↥A) (by simpa using size)
  refine ⟨f.trans (Function.Embedding.subtype _),fun k => ?_⟩
  obtain ⟨m,out⟩ := mem_sdiff.mp (f k).property
  simp only [mem_union,not_or] at out
  exact ⟨m,out.1,ok _ (allOn _ m) out.2⟩

theorem continuations (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) (h+5))
    (on : y ∈ rows i) (big : D+h+4 < (wideRows rows L y).card)
    (B : Finset (Fin p)) (cost : B.card ≤ h) :
    ∃ g : Fin D ↪ Fin p, ∀ k, g k ∉ B ∧ Single rows i (g k) y ∧
      ∃ u : Fin L ↪ Fin n, ∀ l, Before rows (g k) y (u l) := by
  obtain ⟨g,good⟩ := choose_rows (D := D) free on (wideRows rows L y) (by omega)
    (fun _ m => List.mem_of_mem_take (mem_filter.mp m).2) B cost
  refine ⟨g,fun k => ?_⟩
  obtain ⟨m,off,one⟩ := good k
  have hit : y ∈ (rows (g k)).take ((rows (g k)).length-L) := (mem_filter.mp m).2
  have mem : y ∈ rows (g k) := List.mem_of_mem_take hit
  have lt := (List.mem_take_iff_idxOf_lt mem).mp hit
  obtain ⟨u,e⟩ := interval_embedding (S := L) (rows (g k)) (ss _)
    (a := (rows (g k)).idxOf y + 1) (by omega)
  exact ⟨off,one,u,fun l => ⟨mem,(e l).1,by rw [(e l).2]; omega⟩⟩

theorem external (free : BridgeFree (Before rows) (h+5)) (rich : Rich rows (D+h+4))
    (on : z ∈ rows j) (i : Fin p) (B : Finset (Fin p)) (cost : B.card ≤ h) :
    ∃ r : Fin D ↪ Fin p, ∀ l, r l ∉ B ∧ r l ≠ i ∧ Single rows j (r l) z ∧ z ∈ rows (r l) := by
  have bound : (insert i B).card ≤ h+1 := (card_insert_le ..).trans (by omega)
  have hit : ∀ c ∈ incident rows z, z ∈ rows c := fun _ m => (mem_filter.mp m).2
  obtain ⟨g,good⟩ := choose_rows (D := D) (h := h+1)
    free on (incident rows z)
    (by have := rich on; omega) hit (insert i B) bound
  refine ⟨g,fun k => ?_⟩
  obtain ⟨m,off,one⟩ := good k
  simp only [mem_insert,not_or] at off
  exact ⟨off.2,off.1,one,hit _ m⟩

end OnlineReachabilityPreservers.Detour.Ledger
