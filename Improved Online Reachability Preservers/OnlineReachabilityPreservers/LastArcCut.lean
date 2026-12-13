import OnlineReachabilityPreservers.LastArcBlocks

/-! Allow one small exceptional set at each occurrence. The keys can
record path indices, vertices, blocks or individual incidences. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.LastArc
open Finset Detour OrderedExpansion NarrowBudget HalfCrossing AllCrossings
local notation "Before" => SourceAudit.BeforeIn
variable {n p W h L : ℕ} {src rows : Fin p → List (Fin n)} {i j c a : Fin p} {x y z t : Fin n}

open Comparison RowBand
open scoped Classical
variable {K : Type*} [Fintype K] [DecidableEq K] {b r M : ℕ}

def Covered (src rows : Family n p) (W b : ℕ) (key : Fin p × Fin n → K)
    (i : Fin p) (y : Fin n) : Prop :=
  ∃ B : Finset K, key (i,y) ∉ B ∧ B.card ≤ b ∧
    ∀ ⦃j a x z⦄, Exposed src rows W i j a x y z →
      key (i,x) ∈ B ∨ key (j,y) ∈ B ∨ key (j,z) ∈ B ∨ key (a,x) ∈ B ∨ key (a,z) ∈ B

noncomputable def pool (src rows : Family n p) (W b : ℕ) (key : Fin p × Fin n → K) (i : Fin p) :=
  (rows i).filter fun y => decide (Covered src rows W b key i y)

omit [Fintype K] [DecidableEq K] in
theorem restrict {out : Family n p} (ss : ∀ i, (rows i).Nodup)
    (sub : ∀ i, (out i).Sublist (rows i)) (e : Exposed src out W i j a x y z) :
    Exposed src rows W i j a x y z := by
  obtain ⟨⟨tri,prior,early⟩,lt,last,first⟩ := e
  have lift {c u v} (h : Before out c u v) := listBefore_of_sublist (ss c) (sub c) h
  exact ⟨⟨⟨tri.ij,tri.ai,tri.aj,lift tri.first,lift tri.last,lift tri.direct⟩,prior,early⟩,lt,
    ⟨lift last.1,last.2⟩,⟨lift first.1,first.2⟩⟩

theorem cut (ss : ∀ i, (rows i).Nodup) (pb : 0 < b) (W : ℕ)
    (src : Family n p) (key : Fin p × Fin n → K) :
    ∃ out, (∀ i, (out i).Sublist (rows i)) ∧ mass (pool src rows W b key) ≤ 4*b*mass out ∧
      ∀ ⦃i j a x y z⦄, Exposed src out W i j a x y z → False := by
  let A := pool src rows W b key
  have sub (i) : (A i).Sublist (rows i) := List.filter_sublist
  have pick (i : Fin p) (y : Fin n) :
      ∃ B : Finset K, key (i,y) ∉ B ∧ B.card ≤ b ∧
        (y ∈ A i → ∀ ⦃j a x z⦄, Exposed src rows W i j a x y z →
          key (i,x) ∈ B ∨ key (j,y) ∈ B ∨ key (j,z) ∈ B ∨ key (a,x) ∈ B ∨ key (a,z) ∈ B) := by
    by_cases mem : y ∈ A i
    · have hit : Covered src rows W b key i y := of_decide_eq_true (List.mem_filter.mp mem).2
      obtain ⟨B,miss,size,cover⟩ := hit
      exact ⟨B,miss,size,fun _ => cover⟩
    exact ⟨∅,by simp,by simp,fun m => (mem m).elim⟩
  choose B off size hit using pick
  obtain ⟨out,part,share,avoid⟩ := cut_incidence key (fun i => (sub i).nodup (ss i)) pb
    (fun e => B e.1 e.2) (fun e => off _ _) (fun e => size _ _)
  have inside i := (part i).trans (sub i)
  refine ⟨out,inside,share,?_⟩
  intro i j a x y z e
  have tri := e.1.1
  have live := tri.first.2.1
  have guard := avoid i y live
  rcases hit i y ((part i).subset live) (restrict ss inside e) with k|k|k|k|k
  · exact guard _ _ tri.first.1 k
  · exact guard _ _ tri.last.1 k
  · exact guard _ _ tri.last.2.1 k
  · exact guard _ _ tri.direct.1 k
  exact guard _ _ tri.direct.2.1 k

end OnlineReachabilityPreservers.LastArc
