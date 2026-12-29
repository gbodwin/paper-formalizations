import UniqueShortestPaths.Preprocess

/-! §2.3, printed pp. 13–14. Splicing preserves boundary. It can restore
strong metrizability, even when both deleted paths have three vertices.
The corrected use of skipping only needs impossibility on consistent input. -/
noncomputable section
namespace UniqueShortestPaths.SkipAudit
variable {V I : Type*}

theorem append (p q : Path V) (h : p.target = q.source) :
    (q.join p).source = p.source ∧ (q.join p).target = q.target ∧
    (q.join p).flow = p.flow + q.flow := by
  induction p with
  | last x => exact ⟨h.symm,rfl,(zero_add _).symm⟩
  | step x p ih =>
    obtain ⟨a,b,c⟩ := ih h
    exact ⟨rfl,b,by simp only [Path.join, Path.flow, a, c, add_assoc]⟩

/-- The original skips q between the last vertex of l and first of r. -/
def old (l r : Path V) := (Path.step l.target r).join l
def merged (l q r : Path V) := (r.join q).join l

theorem boundary (l q r : Path V) (hs : l.target = q.source) (ht : q.target = r.source) :
    (merged l q r).boundary = (old l r).boundary + q.boundary := by
  obtain ⟨a,b,c⟩ := append q r ht
  obtain ⟨d,e,f⟩ := append l (r.join q) (hs.trans a.symm)
  obtain ⟨g,h,k⟩ := append l (Path.step l.target r) rfl
  simp only [Path.boundary,merged,old,d,e,f,b,c,g,h,k,Path.target,Path.flow]
  rw [hs,ht]
  abel

theorem weighted (l q r : Path V) (hs : l.target = q.source) (ht : q.target = r.source)
    (x y z : ℝ) :
    (x-z) • (old l r).boundary + (y-z) • q.boundary + z • (merged l q r).boundary =
    x • (old l r).boundary + y • q.boundary := by
  rw [boundary _ _ _ hs ht,smul_add,sub_smul,sub_smul]
  abel

/-- The same identity for splitting a closed subwalk off at a repeated node. -/
theorem split_cycle (l q r : Path V) (hs : l.target = q.source) (ht : q.target = r.source)
    (he : q.source = q.target) :
    (merged l q r).boundary = (r.join l).boundary + q.boundary := by
  obtain ⟨a,b,c⟩ := append q r ht
  obtain ⟨d,e,f⟩ := append l (r.join q) (hs.trans a.symm)
  obtain ⟨g,h,k⟩ := append l r (hs.trans (he.trans ht))
  simp only [Path.boundary,merged,d,e,f,b,c,g,h,k,he,edge_diag]
  abel

theorem rejects [Fintype V] {P : I → Path V} (i j : I) (hl : 3 ≤ (P i).nodes.length)
    (h : [(P i).source,(P i).target] <:+: (P j).nodes) : ¬ Strong P := by
  intro hs
  exact no_skip (strong_regular hs).1 (strong_regular hs).2 i j hl h

def l : Path (Fin 4) := .step 0 (.last 1)
def q : Path (Fin 4) := .step 1 (.step 2 (.last 3))
def r : Path (Fin 4) := .last 3
def before (i : Bool) := if i then q else old l r
def after (_ : Unit) := merged l q r

theorem counterexample :
    (before false).nodes = [0,1,3] ∧ (before true).nodes = [1,2,3] ∧
    (after ()).nodes = [0,1,2,3] ∧
    (∀ i, (before i).Simple) ∧
    (before false).boundary + (before true).boundary = (after ()).boundary ∧
    ¬ Strong before ∧ Strong after := by
  refine ⟨rfl,rfl,rfl,?_,(boundary l q r rfl rfl).symm,?_,?_⟩
  · intro i; cases i <;> simp [Path.Simple, Path.nodes,before,l,q,r,old,Path.join,Path.target]
  · exact rejects (P := before) true false (by decide +revert) ⟨[0],[],rfl⟩
  exact LP.small after (by intro i; cases i; simp [Path.Simple,Path.nodes,after,merged,Path.join,l,q,r]) (by simp)

end UniqueShortestPaths.SkipAudit
end
