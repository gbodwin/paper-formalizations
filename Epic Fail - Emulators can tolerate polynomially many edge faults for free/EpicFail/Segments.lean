import EpicFail.DoubleCut

/-! Lemma 7.1. Shortest segments in the graph with all failures removed. -/
namespace EpicFail.Search.Segments
open EpicFail.Odd
variable {V : Type*} [DecidableEq V] {J F : Edges V} {xs : List V}
  {u v x y z : V} {a b l : List V} {t k : ℕ}

/-- A stored label is globally shortest even if several shortest paths tie. -/
theorem least (full : ∀ z, z ∈ xs) (h : (u,a) ∈ table J xs v t)
    (p : Path J u v b) : a.length ≤ b.length := by
  induction t generalizing u a b with
  | zero => simp [table] at h; simp [h.2]
  | succ t ih =>
    have bound := (invariant full h).2.1
    rw [table] at h
    obtain ⟨x,_,hx⟩ := List.mem_filterMap.mp h
    unfold extend at hx
    cases g : lookup (table J xs v t) x with
    | some c =>
      simp only [g,Option.some.injEq,Prod.mk.injEq] at hx
      obtain ⟨rfl,rfl⟩ := hx
      exact ih (lookup_some g) p
    | none =>
      rw [g] at hx
      obtain ⟨⟨w,c⟩,_,eq⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      by_contra! short
      obtain ⟨_,hit⟩ := complete full p (show b.length ≤ t by omega)
      exact lookup_none g hit

theorem shortest (full : ∀ z, z ∈ xs) (p : Path J u v b) (le : b.length ≤ k) :
    ∃ a, search J xs u v k = some a ∧ a.length ≤ b.length := by
  cases h : search J xs u v k with
  | none => exact (absent full h p le).elim
  | some a => exact ⟨a,rfl,least full (lookup_some h) p⟩

/-- An intersection gives a walk avoiding every failed edge. Propagate
reachability backwards instead of assuming this walk itself is simple. -/
theorem via (full : ∀ z, z ∈ xs) (inc : Within J u a) (hz : z ∈ u::a)
    (seen : Seen (table J xs v k) z) : Seen (table J xs v (k+a.length)) u := by
  induction a generalizing u with
  | nil => simpa using (show Seen (table J xs v k) u from (by simp at hz; rwa [← hz]))
  | cons x a ih =>
    rw [List.length_cons,← Nat.add_assoc,table]
    rcases List.mem_cons.mp hz with rfl|hz
    · apply persist (full _)
      obtain ⟨l,hl⟩ := seen
      obtain ⟨p,le,_⟩ := invariant full hl
      exact complete full p (le.trans (Nat.le_add_right ..))
    · exact advance (full _) (inc _ (List.mem_cons_self ..))
        (ih (fun _ h => inc _ (List.mem_cons_of_mem _ h)) hz)

theorem disjoint (full : ∀ z, z ∈ xs) (pass : search J xs u v t = none)
    (p : Path J u x a) (q : Path J y v b) (len : a.length+b.length ≤ t) :
    List.Disjoint (u::a) (y::b) := by
  intro z hz hw
  have seen : Seen (table J xs v b.length) z := by
    obtain ⟨l,hl⟩ := complete full q (le_refl _)
    rcases List.mem_cons.mp hw with rfl|hw
    · exact ⟨l,hl⟩
    · obtain ⟨c,d,rfl⟩ := List.mem_iff_append.mp hw
      have inc := q.inc
      have fin := q.finish
      have nd := q.simple
      rw [finish_append,List.getLastD_cons] at fin
      rw [← List.cons_append,List.nodup_append] at nd
      have r : Path J z v d := by
        refine ⟨?_,fin,nd.2.1⟩
        intro e he
        apply inc
        rw [edges_append,edges]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ he)
      exact complete full r (by simp; omega)
  obtain ⟨l,hl⟩ := via full p.inc hz seen
  obtain ⟨r,le,_⟩ := invariant full hl
  exact absent full pass r (by omega)

end EpicFail.Search.Segments
