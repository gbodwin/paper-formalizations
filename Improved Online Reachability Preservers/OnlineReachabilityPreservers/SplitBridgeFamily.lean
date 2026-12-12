import OnlineReachabilityPreservers.SplitCellProjection

/-! Distinct sets of original incidences that can support a forbidden
bridge after deletions, a rectangle restriction and the two splits. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.IncidenceSample
open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p k : ℕ} {rows : Fin p → List (Fin n)} {half : Bool}

noncomputable def splitSets (half : Bool) (k : ℕ) (rows : Fin p → List (Fin n)) :
    Finset (Finset (Fin p × Fin n)) := by
  classical
  exact univ.filter fun e => ∃ (kept : Fin p → List (Fin n)),
    (∀ i, (kept i).Sublist (rows i)) ∧
    ∃ (A : Finset (Fin n)) (B : Finset (Fin p)) (D L d : ℕ), d+2 ≤ k ∧
      ∃ b : Bridge (Before (listRegularizedPaths (restrictListPaths kept A B) D L)) d,
        (half = true → b.arc (Fin.last d) < b.river) ∧
        e = footprint b (sourceCell kept A B D L)

theorem splitSets_size (simple : ∀ i, (rows i).Nodup)
    {e} (he : e ∈ splitSets half k rows) :
    ∃ m, 2 ≤ m ∧ m ≤ k ∧ e.card = 2*m := by
  classical
  obtain ⟨kept,sub,A,B,D,L,d,limit,b,_,rfl⟩ := (mem_filter.mp he).2
  exact ⟨d+2,by omega,limit,footprint_card b _ (sourceCell_one (fun i => (sub i).nodup (simple i)))⟩

theorem splitSets_hit {deleted : Finset (Fin p × Fin n)}
    (hit : ∀ e ∈ splitSets half k rows, ∃ t ∈ e, t ∈ deleted)
    (A : Finset (Fin n)) (B : Finset (Fin p)) (D L : ℕ) :
    localOrderAdmissible half k
      (listRegularizedPaths (restrictListPaths (erasePieceIncidences rows deleted) A B) D L) := by
  classical
  let kept := erasePieceIncidences rows deleted
  let pieces := listRegularizedPaths (restrictListPaths kept A B) D L
  have no {d : ℕ} (limit : d+2 ≤ k) (b : Bridge (Before pieces) d)
      (early : half = true → b.arc (Fin.last d) < b.river) : False := by
    obtain ⟨t,ht,on⟩ := hit (footprint b (sourceCell kept A B D L))
      (mem_filter.mpr ⟨mem_univ _,kept,erasePieceIncidences_sublist rows deleted,
        A,B,D,L,d,limit,b,early,rfl⟩)
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact (mem_erasePieceIncidences.mp (sourceCell_mem (rows := kept) (A := A) (B := B)
      (D := D) (L := L) (corner_mem b i))).2 on
  cases half
  · exact fun {_} limit => ⟨fun b => no limit b (by simp)⟩
  exact fun {_} limit b early => no limit b (fun _ => early)

end OnlineReachabilityPreservers.IncidenceSample
