import Oracle.Observations
namespace Oracle.DistanceProgram
open SimpleGraph Finset Classical
noncomputable section
variable {V A : Type} {k : ℕ} {u v : V}

/-- Follow a fixed legal outcome at draws. For deterministic trees this is
ordinary execution. -/
def run (G : SimpleGraph V) : {k : ℕ} → DistanceProgram V A k → A
  | _,.ret x => x
  | _,.ask a b f => (f (reply G a b)).run G
  | _,.draw _ h f => (f h.choose).run G

def probes : {k : ℕ} → DistanceProgram V A k → Finset (V × V)
  | _,.ret _ => ∅
  | _,.ask a b f => insert (a,b) (insert (b,a) (f (reply ⊥ a b)).probes)
  | _,.draw _ h f => (f h.choose).probes

theorem count (t : DistanceProgram V A k) : t.probes.card ≤ 2*k := by
  induction t with
  | ret => simp [probes]
  | draw _ h _ ih => exact ih h.choose
  | ask x y f ih =>
    rw [probes]
    apply (card_insert_le _ _).trans
    apply (Nat.add_le_add_right (card_insert_le _ _) _).trans
    have := ih (reply ⊥ x y)
    omega

theorem on_edge (t : DistanceProgram V A k) (h : (u,v) ∉ t.probes) :
    t.run (edge u v) = t.run ⊥ := by
  induction t with
  | ret => rfl
  | draw _ w _ ih => exact ih w.choose h
  | ask x y f ih =>
    simp only [probes,mem_insert,not_or] at h
    have e : reply (edge u v) x y = reply ⊥ x y := by
      by_cases a : x = y
      · simp [reply,a]
      · have d := indistinguishable (a := x) h.1 h.2.1
        rw [endpoint,endpoint,reachable_bot] at d
        simp [reply,d,a]
    rw [run,run,e]
    exact ih _ h.2.2

/-- Under the promise of exactly one edge, at most one unordered pair
can be left unqueried on the null trace. -/
theorem single_edge_lower [Fintype V] (t : DistanceProgram V (SimpleGraph V) k)
    (recovers : ∀ u v, u ≠ v → t.run (edge u v) = edge u v) :
    Fintype.card V * Fintype.card V - Fintype.card V ≤ 2*k+2 := by
  have size := t.count
  by_cases sub : (univ : Finset V).offDiag ⊆ t.probes
  · simpa [offDiag_card] using (card_le_card sub).trans (size.trans (Nat.le_add_right _ 2))
  obtain ⟨⟨u,v⟩,pair,n⟩ := not_subset.mp sub
  have eq := (recovers u v (mem_offDiag.mp pair).2.2).symm.trans (t.on_edge n)
  have all : (univ : Finset V).offDiag ⊆ insert (u,v) (insert (v,u) t.probes) := by
    rintro ⟨x,y⟩ m
    by_cases hit : (x,y) ∈ t.probes
    · exact mem_insert_of_mem (mem_insert_of_mem hit)
    have ne := (mem_offDiag.mp m).2.2
    have a := (recovers x y ne).symm.trans (t.on_edge hit)
    have b : (edge u v).Adj x y := by
      rw [eq,← a]; exact (edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl,rfl⟩,ne⟩
    simp only [edge_adj] at b
    simp only [mem_insert,Prod.mk.injEq]
    grind
  have z := card_le_card all
  rw [offDiag_card,card_univ] at z
  have := card_insert_le (u,v) (insert (v,u) t.probes)
  have := card_insert_le (v,u) t.probes
  omega
end
end Oracle.DistanceProgram
