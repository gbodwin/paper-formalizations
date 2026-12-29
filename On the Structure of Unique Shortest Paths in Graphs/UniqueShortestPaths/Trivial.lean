import UniqueShortestPaths.Subsystem

/-! Separate check of §4.1's short-path question. No reduction or
simplicity is imposed on the gray side. -/
noncomputable section
namespace UniqueShortestPaths
open scoped Classical
variable {V U I : Type*}

theorem Path.arc_segment {p : Path V} {e : Arc V} (he : 0 < p.flow e) :
    [e.val.1, e.val.2] <:+: p.nodes := by
  induction p with
  | last => simp [flow] at he
  | step a p ih =>
    by_cases h : e.val = (a,p.source)
    · rw [h]
      exact ⟨[],p.nodes.tail,by cases p <;> simp [nodes,source]⟩
    exact List.infix_cons (ih (by simpa [flow,edge_apply,h] using he))

theorem Consistent.agree {P : I → Path V} (hs : ∀ i, (P i).Simple)
    (hc : Consistent P) (i : I) (q : Path V) (hw : q.Walk (used P))
    (h1 : q.source = (P i).source) (h2 : q.target = (P i).target)
    (h : 3 ≤ q.nodes.length → q ∈ Set.range P) : q = P i := by
  by_cases hl : 3 ≤ q.nodes.length
  · obtain ⟨j,rfl⟩ := h hl
    exact hc.unique hs _ _ h1 h2
  cases q with
  | last a =>
    have e : (P i).source = (P i).target := h1.symm.trans h2
    exact (congrArg Path.last h1).trans (Path.same_singleton (hs i) e).symm
  | step a q =>
    cases q with
    | step b r => cases r <;> simp [Path.nodes] at hl
    | last b =>
      have hn : a ≠ b := hw.1.1
      obtain ⟨j,hj⟩ := hw.2 _ (Path.flow_head hw.1.1)
      exact hc j i _ _ (Path.arc_segment hj) (List.infix_refl _) h1 h2 hn

theorem no_skip {P : I → Path V} (hs : ∀ i, (P i).Simple) (hc : Consistent P)
    (i j : I) (hl : 3 ≤ (P i).nodes.length) :
    ¬ [(P i).source,(P i).target] <:+: (P j).nodes := by
  intro h
  let q := Path.step (P i).source (.last (P i).target)
  have he : P i = q := hc i j _ q (List.infix_refl _) h rfl rfl (long_distinct (hs i) hl)
  rw [he] at hl
  simp [q,Path.nodes] at hl

def longOnly (S : Set (Path V)) := {p ∈ S | 3 ≤ p.nodes.length}

theorem Pairing.survives {P Q : I → Path U} (b : Pairing P Q) (f : U → V)
    (hs : ∀ i, ((P i).relabel f).Simple) (hc : Consistent fun i => (P i).relabel f)
    (hd : imagePaths P f ≠ imagePaths Q f) :
    ¬ longOnly (imagePaths Q f) ⊆ longOnly (imagePaths P f) := by
  intro h
  let A i := (P i).relabel f
  have hw (i : I) : (A i).Walk (used A) :=
    ⟨Path.simple_proper (hs i),fun _ he => ⟨i,he⟩⟩
  apply hd
  symm
  apply congrArg Set.range
  funext i
  exact hc.agree hs i _ (b.transfer f hw i) (by simp [b.start]) (by simp [b.finish])
    fun hl => (h ⟨⟨i,rfl⟩,hl⟩).1
end UniqueShortestPaths
