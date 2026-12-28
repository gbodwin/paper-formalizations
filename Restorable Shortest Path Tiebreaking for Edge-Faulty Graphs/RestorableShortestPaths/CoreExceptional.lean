import RestorableShortestPaths.CoreRunBudget

/-!
# Empty source sets and networks with at most one vertex

When no sources participate the pipeline stays empty on every possible
weight draw. The local stopping test then reports an empty source list.
A network with no edges and at most one vertex needs no transmissions.
-/

namespace RestorableShortestPaths.Distributed.Discovery

open Local

variable {n D : Nat} {G : Graph (Fin n)} {S : Finset (Fin n)}

theorem live_empty (net : Inputs n) (bits k : Nat) :
    live net bits ∅ k = fun _ _ => none := by
  rw [live_eq]
  induction k with
  | zero => funext x s; simp [run,start]
  | succ k ih =>
    have he : emit bits k (fun _ : Fin n => none) = none := by
      cases he : emit bits k (fun _ : Fin n => none) with
      | none => rfl
      | some p => obtain ⟨_,_,h,_⟩ := emit_iff.mp he;contradiction
    funext x s
    simp only [run,ih,he,advance]
    have hn : pool (bits := bits) (net x) (fun _ => none) (fun _ => none) s = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      simp [pool_mem]
    rw [hn]
    rfl

theorem counted_empty (net : Inputs n) (bits D : Nat) : Counted net bits D ∅ := by
  intro x
  have he (k : Nat) : seen (live net bits ∅ k x) = ∅ := by simp [live_empty,seen]
  have hd (k : Nat) : done D k (live net bits ∅ k x) = true ↔ D ≤ k :=
    by simp [done,he]
  have hh := watch_first (fun k => done D k (live net bits ∅ k x)) (Nat.le_add_right D n)
    ((hd D).mpr (Nat.le_refl _)) (fun j hj hs => hj.not_ge ((hd j).mp hs))
  rw [counted,hh,Option.map_some,he,Finset.card_empty,Nat.add_zero]

def Trivial (G : Graph (Fin n)) (S : Finset (Fin n)) : Prop :=
  (edges (graphOf (∅ : Finset (Arc (Fin n))))).card = 0 ∧
    ∀ f, Preserver G (graphOf ∅) S S f

theorem small_sources (G : Graph (Fin n)) (hs : S.card ≤ 1) : Trivial G S := by
  have he := graphOf_count (∅ : Finset (Arc (Fin n)))
  rw [Finset.card_empty] at he
  refine ⟨Nat.eq_zero_of_le_zero he,?_⟩
  intro f
  refine ⟨fun hx => False.elim (by simpa using hx.2),?_⟩
  intro F _ _ x hx y hy
  obtain rfl := Finset.card_le_one.mp hs x hx y hy
  simp

theorem tiny (G : Graph (Fin n)) (S : Finset (Fin n)) (hn : n < 2) : Trivial G S :=
  small_sources G ((show S.card ≤ n by simpa using S.card_le_univ).trans (by omega))

theorem tiny_spanner (G : Graph (Fin n)) (hn : n < 2) (f : Nat) :
    Spanner G (graphOf ∅) f 4 ∧ (edges (graphOf (∅ : Finset (Arc (Fin n))))).card = 0 := by
  obtain ⟨he,h⟩ := tiny G Finset.univ hn
  refine ⟨⟨(h f).1,?_⟩,he⟩
  intro F _ _ s t p _
  obtain rfl : s = t := Fin.ext (by omega)
  exact ⟨_,.nil _,Nat.zero_le _⟩

theorem indexed (G : Graph (Fin n)) :
    ∃ m, ∃ edge : Fin m → Arc (Fin n), Presentation G (List.ofFn edge) := by
  obtain ⟨E,h⟩ := (finiteVertices.edges G).presentation
  exact ⟨E.length,E.get,by simpa using h⟩

end RestorableShortestPaths.Distributed.Discovery
