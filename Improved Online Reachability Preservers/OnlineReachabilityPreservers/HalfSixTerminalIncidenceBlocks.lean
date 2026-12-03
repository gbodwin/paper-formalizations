import OnlineReachabilityPreservers.HalfSixIncidenceCuts

/-! Reduce the half-six output-average problem to dense terminal
blocks of the incidence graph. The decomposition preserves the given
cutoff for connected simple ordered families of positive mass. -/

namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn

noncomputable local instance {n p : ℕ} (paths : Fin p → List (Fin n)) :
    Fintype (pathIncidenceGraph paths).ConnectedComponent := by
  classical
  exact inferInstance

/-- A proper incidence cut leaves at least two components other than
the isolated component of the omitted row or vertex. -/
def HasProperIncidenceCut {n p : ℕ} (paths : Fin p → List (Fin n)) : Prop :=
  (∃ r : Fin p, ∃ c d : (pathIncidenceGraph (omitIncidenceRow paths r)).ConnectedComponent,
    c ≠ d ∧ (Sum.inl r : Fin p ⊕ Fin n) ∉ c.supp ∧ (Sum.inl r : Fin p ⊕ Fin n) ∉ d.supp) ∨
  (∃ v : Fin n, ∃ c d : (pathIncidenceGraph (omitIncidenceVertex paths v)).ConnectedComponent,
    c ≠ d ∧ (Sum.inr v : Fin p ⊕ Fin n) ∉ c.supp ∧ (Sum.inr v : Fin p ⊕ Fin n) ∉ d.supp)

private theorem exists_distinct_components_of_empty {A : Type*} {G : SimpleGraph A}
    (empty : G = ⊥) {root a b : A} (diff : a ≠ b) (offA : root ≠ a) (offB : root ≠ b) :
    ∃ c d : G.ConnectedComponent, c ≠ d ∧ root ∉ c.supp ∧ root ∉ d.supp := by
  subst G
  exact ⟨_,_,
    fun same => diff (by simpa using (SimpleGraph.ConnectedComponent.eq.mp same :
      (⊥ : SimpleGraph A).Reachable a b)),
    by simpa [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] using offA,
    by simpa [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] using offB⟩

theorem hasProperIncidenceCut_of_one_row {n : ℕ} (paths : Fin 1 → List (Fin n))
    (enough : 2 ≤ n) : HasProperIncidenceCut paths := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have empty : pathIncidenceGraph (omitIncidenceRow paths 0) = ⊥ := by
    ext x y
    cases x <;> cases y <;> simp [pathIncidenceGraph,omitIncidenceRow,Subsingleton.elim (α := Fin 1) _ 0]
  have diff : a ≠ b := fun eq => by have e := congrArg Fin.val eq; simp [a,b] at e
  exact Or.inl ⟨0,exists_distinct_components_of_empty empty
    (fun same => diff (Sum.inr.inj same)) (by simp) (by simp)⟩

theorem hasProperIncidenceCut_of_one_vertex {p : ℕ} (paths : Fin p → List (Fin 1))
    (enough : 2 ≤ p) : HasProperIncidenceCut paths := by
  let a : Fin p := ⟨0,by omega⟩
  let b : Fin p := ⟨1,by omega⟩
  have empty : pathIncidenceGraph (omitIncidenceVertex paths 0) = ⊥ := by
    ext x y
    cases x <;> cases y <;> simp [pathIncidenceGraph,omitIncidenceVertex,Subsingleton.elim (α := Fin 1) _ 0]
  have diff : a ≠ b := fun eq => by have e := congrArg Fin.val eq; simp [a,b] at e
  exact Or.inr ⟨0,exists_distinct_components_of_empty empty
    (fun same => diff (Sum.inl.inj same)) (by simp) (by simp)⟩

/-- A positive terminal branch is one edge or has at least two
available endpoints on each side. -/
theorem incidenceCutFree_dimensions {n p : ℕ} (paths : Fin p → List (Fin n)) (hn : 0 < n) (hp : 0 < p)
    (terminal : ¬ HasProperIncidenceCut paths) :
    (n = 1 ∧ p = 1) ∨ (2 ≤ n ∧ 2 ≤ p) := by
  by_cases enoughN : 2 ≤ n
  · by_cases enoughP : 2 ≤ p
    · exact Or.inr ⟨enoughN,enoughP⟩
    · have eqP : p = 1 := by omega
      subst p
      exact (terminal (hasProperIncidenceCut_of_one_row paths enoughN)).elim
  · have eqN : n = 1 := by omega
    subst n
    by_cases enoughP : 2 ≤ p
    · exact (terminal (hasProperIncidenceCut_of_one_vertex paths enoughP)).elim
    · exact Or.inl ⟨rfl,by omega⟩


/-- An ordered family with finite row and vertex budgets. -/
structure OrderedIncidenceFamily where
  vertices : ℕ
  rows : ℕ
  paths : Fin rows → List (Fin vertices)

def OrderedIncidenceFamily.mass (F : OrderedIncidenceFamily) : ℕ :=
  ∑ i, (F.paths i).length

def OrderedIncidenceFamily.excess (F : OrderedIncidenceFamily) : ℤ :=
  (F.mass : ℤ) - F.vertices - F.rows + 1

/-- A nontrivial connected piece at which the cut recursion has stopped. -/
def OrderedIncidenceFamily.IsTerminal (F : OrderedIncidenceFamily) (k : ℕ) : Prop :=
  2 ≤ F.vertices ∧ 2 ≤ F.rows ∧ (∀ i, (F.paths i).Nodup) ∧
    HalfBridgeFree (Before F.paths) k ∧ (pathIncidenceGraph F.paths).Connected ∧
    ¬ HasProperIncidenceCut F.paths

private theorem eq_of_mem_component_of_isolated {V : Type*} {G : SimpleGraph V} {u v : V}
    (c : G.ConnectedComponent) (isolated : ∀ w, ¬ G.Adj u w)
    (hu : u ∈ c.supp) (hv : v ∈ c.supp) : u = v := by
  have reach : G.Reachable u v := SimpleGraph.ConnectedComponent.eq.mp
    ((c.mem_supp_iff u).mp hu |>.trans ((c.mem_supp_iff v).mp hv).symm)
  obtain ⟨walk⟩ := reach
  cases walk with
  | nil => rfl
  | cons h _ => exact (isolated _ h).elim

private theorem incidenceRowCutBranch_outside {n p : ℕ} (paths : Fin p → List (Fin n))
    (r : Fin p) (c : (pathIncidenceGraph (omitIncidenceRow paths r)).ConnectedComponent)
    (pos : 0 < ∑ i, (incidenceRowCutBranchPaths paths r c i).length) :
    (Sum.inl r : Fin p ⊕ Fin n) ∉ c.supp := by
  intro inside
  have empty (i : incidenceRowCutBranchRows paths r c) : incidenceRowCutBranchPaths paths r c i = [] := by
    cases e : incidenceRowCutBranchPaths paths r c i with
    | nil => rfl
    | cons w rest =>
      have impossible := eq_of_mem_component_of_isolated c (u := Sum.inl r) (v := Sum.inr w.val)
        (by rintro (j|v) <;> simp [pathIncidenceGraph, omitIncidenceRow])
        inside (mem_incidenceComponentVertices.mp w.property)
      cases impossible
  simp [empty] at pos

private theorem incidenceVertexCutBranch_outside {n p : ℕ} (paths : Fin p → List (Fin n))
    (v : Fin n) (c : (pathIncidenceGraph (omitIncidenceVertex paths v)).ConnectedComponent)
    (pos : 0 < ∑ i, (incidenceVertexCutBranchPaths paths v c i).length) :
    (Sum.inr v : Fin p ⊕ Fin n) ∉ c.supp := by
  intro inside
  have absent (i : incidenceComponentRows (omitIncidenceVertex paths v) c) : False := by
    have impossible := eq_of_mem_component_of_isolated c (u := Sum.inr v) (v := Sum.inl i.val)
      (by rintro (j|w) <;> simp [pathIncidenceGraph, omitIncidenceVertex])
      inside (mem_incidenceComponentRows.mp i.property)
    cases impossible
  have empty (i : incidenceComponentRows (omitIncidenceVertex paths v) c) :
      incidenceVertexCutBranchPaths paths v c i = [] := (absent i).elim
  simp [empty] at pos

private theorem mass_dimensions (F : OrderedIncidenceFamily) (pos : 0 < F.mass) :
    0 < F.vertices ∧ 0 < F.rows := by
  obtain ⟨n,p,paths⟩ := F
  change 0 < ∑ i, (paths i).length at pos
  constructor
  · by_contra! zero
    change n ≤ 0 at zero
    have eq : n = 0 := by omega
    subst n
    have empty (i : Fin p) : paths i = [] := by
      cases paths i with
      | nil => rfl
      | cons a _ => exact Fin.elim0 a
    simp [empty] at pos
  · by_contra! zero
    change p ≤ 0 at zero
    have eq : p = 0 := by omega
    subst p
    simp at pos

private theorem singletonFamily_excess (F : OrderedIncidenceFamily)
    (vertices : F.vertices = 1) (rows : F.rows = 1) (simple : ∀ i, (F.paths i).Nodup) :
    F.excess ≤ 0 := by
  obtain ⟨n,p,paths⟩ := F
  change n = 1 at vertices
  change p = 1 at rows
  subst n
  subst p
  have len : (paths 0).length ≤ 1 := by
    rw [← List.toFinset_card_of_nodup (simple 0)]
    exact (card_le_univ _).trans_eq (Fintype.card_fin 1)
  change (↑(∑ i, (paths i).length) : ℤ) - 1 - 1 + 1 ≤ 0
  rw [Fin.sum_univ_one]
  omega


private noncomputable def relabelIncidenceFamily {I V : Type*}
    [LinearOrder I] [Fintype I] [LinearOrder V] [Fintype V] (paths : I → List V) :
    OrderedIncidenceFamily :=
  ⟨Fintype.card V, Fintype.card I, relabelListPathsFin paths⟩

private theorem relabelIncidenceFamily_spec {I V : Type*}
    [LinearOrder I] [Fintype I] [LinearOrder V] [Fintype V]
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup) {k : ℕ}
    (free : HalfBridgeFree (Before paths) k) :
    let F := relabelIncidenceFamily paths
    F.mass = (∑ i, (paths i).length) ∧
      (∀ i, (F.paths i).Nodup) ∧ HalfBridgeFree (Before F.paths) k := by
  obtain ⟨simple', free', mass, _, _⟩ :=
    relabelListPathsFin_spec paths simple (half := true) (k := k) free
  exact ⟨mass, simple', free'⟩

private theorem collect_terminal_families {C : Type*} (s : Finset C)
    (branches : C → OrderedIncidenceFamily) {k : ℕ}
    (descend : ∀ c ∈ s, ∃ pieces : List OrderedIncidenceFamily,
      (∀ F ∈ pieces, F.IsTerminal k) ∧
      (pieces.map fun F => F.vertices - 1).sum ≤ (branches c).vertices - 1 ∧
      (pieces.map fun F => F.rows - 1).sum ≤ (branches c).rows - 1 ∧
      (pieces.map OrderedIncidenceFamily.mass).sum ≤ (branches c).mass ∧
      (branches c).excess ≤ (pieces.map OrderedIncidenceFamily.excess).sum) :
    ∃ pieces : List OrderedIncidenceFamily,
      (∀ F ∈ pieces, F.IsTerminal k) ∧
      (pieces.map fun F => F.vertices - 1).sum ≤ ∑ c ∈ s, ((branches c).vertices - 1) ∧
      (pieces.map fun F => F.rows - 1).sum ≤ ∑ c ∈ s, ((branches c).rows - 1) ∧
      (pieces.map OrderedIncidenceFamily.mass).sum ≤ ∑ c ∈ s, (branches c).mass ∧
      (∑ c ∈ s, (branches c).excess) ≤ (pieces.map OrderedIncidenceFamily.excess).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp⟩
  | @insert c s absent ih =>
    obtain ⟨part,terminal,nFit,pFit,mFit,eFit⟩ := descend c (mem_insert_self c s)
    obtain ⟨rest,termRest,nRest,pRest,mRest,eRest⟩ :=
      ih (fun b hb => descend b (mem_insert_of_mem hb))
    refine ⟨part ++ rest, ?_, ?_, ?_, ?_, ?_⟩
    · intro F h
      exact (List.mem_append.mp h).elim (terminal F) (termRest F)
    all_goals simp only [List.map_append, List.sum_append, sum_insert absent]
    · exact Nat.add_le_add nFit nRest
    · exact Nat.add_le_add pFit pRest
    · exact Nat.add_le_add mFit mRest
    · exact add_le_add eFit eRest

/-- Recursively cut a connected simple ordered family down to nontrivial
terminal pieces, keeping both debited budgets and at least the original
signed incidence excess. Singleton edges have zero excess. -/
theorem exists_terminal_incidence_families (F : OrderedIncidenceFamily) {k : ℕ}
    (simple : ∀ i, (F.paths i).Nodup) (free : HalfBridgeFree (Before F.paths) k)
    (connected : (pathIncidenceGraph F.paths).Connected) (positive : 0 < F.mass) :
    ∃ pieces : List OrderedIncidenceFamily,
      (∀ G ∈ pieces, G.IsTerminal k) ∧
      (pieces.map fun G => G.vertices - 1).sum ≤ F.vertices - 1 ∧
      (pieces.map fun G => G.rows - 1).sum ≤ F.rows - 1 ∧
      (pieces.map OrderedIncidenceFamily.mass).sum ≤ F.mass ∧
      F.excess ≤ (pieces.map OrderedIncidenceFamily.excess).sum := by
  classical
  let Result (G : OrderedIncidenceFamily) := ∃ pieces : List OrderedIncidenceFamily,
      (∀ J ∈ pieces, J.IsTerminal k) ∧
      (pieces.map fun J => J.vertices - 1).sum ≤ G.vertices - 1 ∧
      (pieces.map fun J => J.rows - 1).sum ≤ G.rows - 1 ∧
      (pieces.map OrderedIncidenceFamily.mass).sum ≤ G.mass ∧
      G.excess ≤ (pieces.map OrderedIncidenceFamily.excess).sum
  change Result F
  induction F using (measure OrderedIncidenceFamily.mass).wf.induction with
  | h F ih =>
    have collect {C : Type} [Fintype C] (branches : C → OrderedIncidenceFamily)
        (nBudget : (∑ c, ((branches c).vertices - 1)) ≤ F.vertices - 1)
        (pBudget : (∑ c, ((branches c).rows - 1)) ≤ F.rows - 1)
        (mass : (∑ c, (branches c).mass) = F.mass)
        (excess : F.excess ≤ ∑ c with 0 < (branches c).mass, (branches c).excess)
        (descend : ∀ c, 0 < (branches c).mass → Result (branches c)) : Result F := by
      let s := univ.filter fun c => 0 < (branches c).mass
      obtain ⟨pieces,terminal,nFit,pFit,mFit,eFit⟩ :=
        collect_terminal_families s branches (fun c hc => descend c (mem_filter.mp hc).2)
      refine ⟨pieces,terminal,nFit.trans (le_trans ?_ nBudget),pFit.trans (le_trans ?_ pBudget),
        mFit.trans (le_trans ?_ mass.le),excess.trans eFit⟩
      all_goals exact sum_le_sum_of_subset (subset_univ _)
    by_cases cut : HasProperIncidenceCut F.paths
    · rcases cut with ⟨r,a,b,distinct,aOutside,bOutside⟩ | ⟨v,a,b,distinct,aOutside,bOutside⟩
      · let A := incidenceComponentVertices (omitIncidenceRow F.paths r)
        let B := incidenceRowCutBranchRows F.paths r
        let paths := incidenceRowCutBranchPaths F.paths r
        let branches := fun c => relabelIncidenceFamily (paths c)
        have spec (c) := relabelIncidenceFamily_spec (paths c)
          (fun i => restrictListPath_nodup (simple i.val) (A c))
          (restrictListPaths_halfFree simple free (A c) (B c))
        have mass c : (branches c).mass = ∑ i, (paths c i).length := (spec c).1
        have vertices c : (branches c).vertices = (A c).card := by
          dsimp [branches, relabelIncidenceFamily, paths, A, B]
          exact Fintype.card_coe _
        have rows c : (branches c).rows = (B c).card := by
          dsimp [branches, relabelIncidenceFamily, paths, A, B]
          exact Fintype.card_coe _
        have budgets := incidenceRowCutBranch_debited_budgets F.paths r simple
        refine collect branches (by simpa only [vertices] using budgets.1)
          (by simpa only [rows] using budgets.2)
          (by
            simp only [mass]
            exact (incidenceRowCutBranch_accounting F.paths r simple).2.2)
          (?_) ?_
        · simp only [OrderedIncidenceFamily.excess, mass, vertices, rows]
          exact incidenceRowCutBranch_excess F.paths r simple
        · intro c positive
          have off := incidenceRowCutBranch_outside F.paths r c (by rwa [← mass])
          have lt : (branches c).mass < F.mass := by
            rw [mass]
            by_cases same : a = c
            · exact incidenceRowCutBranch_mass_lt F.paths simple connected r c b
                (fun h => distinct (same.trans h.symm)) bOutside
            · exact incidenceRowCutBranch_mass_lt F.paths simple connected r c a same aOutside
          exact ih (branches c) lt (spec c).2.1 (spec c).2.2
            (pathIncidenceGraph_relabelListPathsFin_connected
              (incidenceRowCutBranchPaths_connected F.paths r c off)) positive
      · let A := incidenceVertexCutBranchVertices F.paths v
        let B := incidenceComponentRows (omitIncidenceVertex F.paths v)
        let paths := incidenceVertexCutBranchPaths F.paths v
        let branches := fun c => relabelIncidenceFamily (paths c)
        have spec (c) := relabelIncidenceFamily_spec (paths c)
          (fun i => restrictListPath_nodup (simple i.val) (A c))
          (restrictListPaths_halfFree simple free (A c) (B c))
        have mass c : (branches c).mass = ∑ i, (paths c i).length := (spec c).1
        have vertices c : (branches c).vertices = (A c).card := by
          dsimp [branches, relabelIncidenceFamily, paths, A, B]
          exact Fintype.card_coe _
        have rows c : (branches c).rows = (B c).card := by
          dsimp [branches, relabelIncidenceFamily, paths, A, B]
          exact Fintype.card_coe _
        have budgets := incidenceVertexCutBranch_debited_budgets F.paths v simple
        refine collect branches (by simpa only [vertices] using budgets.1)
          (by simpa only [rows] using budgets.2)
          (by
            simp only [mass]
            exact (incidenceVertexCutBranch_accounting F.paths v simple).2.2)
          (?_) ?_
        · simp only [OrderedIncidenceFamily.excess, mass, vertices, rows]
          exact incidenceVertexCutBranch_excess F.paths v simple
        · intro c positive
          have off := incidenceVertexCutBranch_outside F.paths v c (by rwa [← mass])
          have lt : (branches c).mass < F.mass := by
            rw [mass]
            by_cases same : a = c
            · exact incidenceVertexCutBranch_mass_lt F.paths simple connected v c b
                (fun h => distinct (same.trans h.symm)) bOutside
            · exact incidenceVertexCutBranch_mass_lt F.paths simple connected v c a same aOutside
          exact ih (branches c) lt (spec c).2.1 (spec c).2.2
            (pathIncidenceGraph_relabelListPathsFin_connected
              (incidenceVertexCutBranchPaths_connected F.paths v c off)) positive
    · obtain ⟨nPos,pPos⟩ := mass_dimensions F positive
      rcases incidenceCutFree_dimensions F.paths nPos pPos cut with ⟨nOne,pOne⟩ | ⟨nTwo,pTwo⟩
      · refine ⟨[], by simp [singletonFamily_excess F nOne pOne simple]⟩
      · refine ⟨[F], ?_⟩
        simp only [List.mem_singleton, forall_eq, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, le_refl, and_true]
        exact ⟨nTwo,pTwo,simple,free,connected,cut⟩


private theorem sum_incidence_families {R : Type*} [AddCommMonoid R]
    (pieces : List OrderedIncidenceFamily) (f : OrderedIncidenceFamily → R) :
    (∑ j : Fin pieces.length, f pieces[j]) = (pieces.map f).sum := by
  rw [← List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map pieces f)

/-- A dense connected input has a terminal piece fitting both original
budgets, with each mean at least one ninth of its original value.
The terminal piece preserves the input's half-bridge cutoff. -/
theorem exists_compatible_terminal_incidence_family (F : OrderedIncidenceFamily) {k : ℕ}
    (simple : ∀ i, (F.paths i).Nodup) (free : HalfBridgeFree (Before F.paths) k)
    (connected : (pathIncidenceGraph F.paths).Connected)
    (dense : 97 * max F.vertices F.rows < F.mass) :
    ∃ G : OrderedIncidenceFamily, G.IsTerminal k ∧
      G.vertices ≤ F.vertices ∧ G.rows ≤ F.rows ∧ 0 < G.mass ∧ G.mass ≤ F.mass ∧
      F.mass * G.vertices ≤ 9 * G.mass * F.vertices ∧
      F.mass * G.rows ≤ 9 * G.mass * F.rows := by
  classical
  have positive : 0 < F.mass := by omega
  obtain ⟨nPos,pPos⟩ := mass_dimensions F positive
  obtain ⟨pieces,terminal,nDebit,pDebit,mUpper,eLower⟩ :=
    exists_terminal_incidence_families F simple free connected positive
  let G (j : Fin pieces.length) := pieces[j]
  have term j : (G j).IsTerminal k := terminal _ (List.getElem_mem j.isLt)
  rw [← sum_incidence_families] at nDebit pDebit mUpper eLower
  change (∑ j, ((G j).vertices - 1)) ≤ F.vertices - 1 at nDebit
  change (∑ j, ((G j).rows - 1)) ≤ F.rows - 1 at pDebit
  change (∑ j, (G j).mass) ≤ F.mass at mUpper
  change F.excess ≤ ∑ j, (G j).excess at eLower
  let T := ∑ j, (G j).mass
  have vertices : (∑ j, (G j).vertices) ≤ 2 * F.vertices := by
    calc
      _ ≤ ∑ j, 2 * ((G j).vertices - 1) := sum_le_sum fun j _ => by
        have := (term j).1
        omega
      _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left 2 (nDebit.trans (Nat.sub_le _ _))
  have rows : (∑ j, (G j).rows) ≤ 2 * F.rows := by
    calc
      _ ≤ ∑ j, 2 * ((G j).rows - 1) := sum_le_sum fun j _ => by
        have := (term j).2.1
        omega
      _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left 2 (pDebit.trans (Nat.sub_le _ _))
  have total : (F.mass : ℤ) - F.vertices - F.rows + 1 ≤ T := calc
    _ ≤ ∑ j, (G j).excess := eLower
    _ ≤ ∑ j, ((G j).mass : ℤ) := sum_le_sum fun j _ => by
      have hv := (term j).1
      simp only [OrderedIncidenceFamily.excess]
      omega
    _ = _ := by simp only [T, Nat.cast_sum]
  have nDense := (Nat.mul_le_mul_left 97 (le_max_left F.vertices F.rows)).trans_lt dense
  have pDense := (Nat.mul_le_mul_left 97 (le_max_right F.vertices F.rows)).trans_lt dense
  have translate : 8 * F.mass ≤ 9 * T := by omega
  have TPos : 0 < T := by omega
  obtain ⟨j,chosenPos,nMean,pMean⟩ :=
    exists_compatible_path_block_of_support_sums (C := 1)
      (Nat.mul_pos (by decide : 0 < 2) nPos) (Nat.mul_pos (by decide : 0 < 2) pPos) TPos
      (fun j => (G j).vertices) (fun j => (G j).rows) (fun j => (G j).mass)
      vertices rows (by simp only [T, one_mul, le_refl])
  have lift {a b : ℕ} (mean : T * a ≤ (4 * 1) * (G j).mass * (2 * b)) :
      F.mass * a ≤ 9 * (G j).mass * b := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8)
    calc
      8 * (F.mass * a) = (8 * F.mass) * a := by ring
      _ ≤ (9 * T) * a := Nat.mul_le_mul_right a translate
      _ = 9 * (T * a) := by ring
      _ ≤ 9 * ((4 * 1) * (G j).mass * (2 * b)) := Nat.mul_le_mul_left _ mean
      _ = _ := by ring
  refine ⟨G j,term j,?_,?_,chosenPos,?_,lift nMean,lift pMean⟩
  · have debit := (single_le_sum (f := fun x => (G x).vertices - 1)
      (fun _ _ => Nat.zero_le _) (mem_univ j)).trans nDebit
    have := (term j).1
    omega
  · have debit := (single_le_sum (f := fun x => (G x).rows - 1)
      (fun _ _ => Nat.zero_le _) (mem_univ j)).trans pDebit
    have := (term j).2.1
    omega
  · exact (single_le_sum (f := fun x => (G x).mass)
      (fun _ _ => Nat.zero_le _) (mem_univ j)).trans mUpper


/-- The output-average bound for dense terminal blocks. Every input is
connected, has both sides of size at least two, and has no proper cut. -/
def DenseTerminalHalfSixOutputBound (K : ℕ) : Prop :=
  ∀ F : OrderedIncidenceFamily, F.IsTerminal 6 →
    10 * max F.vertices F.rows < F.mass →
    ∃ G : OrderedIncidenceFamily, G.vertices ≤ F.vertices ∧ G.rows ≤ F.rows ∧
      (∀ i, (G.paths i).Nodup) ∧ HalfBridgeFree (Before G.paths) 6 ∧
      F.mass ≤ K * G.mass ∧ G.mass ≤ F.mass ∧ listOutputAverageCaps G.paths

/-- It suffices to clean dense terminal blocks. The copy count pays
for the loss in both means and the final integer rounding. -/
theorem connectedDenseIncidenceCoreHalfSixOutputBound_of_terminal {K : ℕ}
    (onTerminal : DenseTerminalHalfSixOutputBound K) :
    ConnectedDenseIncidenceCoreHalfSixOutputBound (18 * K) := by
  intro n p _ _ paths simple free _ connected dense
  let F : OrderedIncidenceFamily := ⟨n,p,paths⟩
  change 97 * max F.vertices F.rows < F.mass at dense
  obtain ⟨G,terminal,nFit,pFit,gPos,gUpper,nMean,pMean⟩ :=
    exists_compatible_terminal_incidence_family F simple free connected dense
  have denseSide {w ambient : ℕ} (wPos : 0 < w)
      (aDense : 97 * ambient < F.mass) (mean : F.mass * w ≤ 9 * G.mass * ambient) :
      10 * w < G.mass := by
    have compare : (9 * (10 * w)) * ambient < (9 * G.mass) * ambient := calc
      _ = (90 * ambient) * w := by ring
      _ ≤ (97 * ambient) * w :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      _ < F.mass * w := Nat.mul_lt_mul_of_pos_right aDense wPos
      _ ≤ _ := mean
    have scaled := Nat.lt_of_mul_lt_mul_right compare
    omega
  have gDense : 10 * max G.vertices G.rows < G.mass := by
    rw [mul_max]
    exact max_lt
      (denseSide (by have := terminal.1; omega)
        ((Nat.mul_le_mul_left 97 (le_max_left _ _)).trans_lt dense) nMean)
      (denseSide (by have := terminal.2.1; omega)
        ((Nat.mul_le_mul_left 97 (le_max_right _ _)).trans_lt dense) pMean)
  obtain ⟨H,vFit,qFit,cleanSimple,cleanFree,retained,hUpper,caps⟩ := onTerminal G terminal gDense
  have productPos : 0 < K * H.mass := gPos.trans_le retained
  obtain ⟨vPos,qPos⟩ := mass_dimensions H (Nat.pos_of_mul_pos_left productPos)
  have lift {small clean ambient : ℕ} (fit : clean ≤ small)
      (mean : F.mass * small ≤ 9 * G.mass * ambient) :
      F.mass * clean ≤ (9 * K) * H.mass * ambient := calc
    _ ≤ F.mass * small := Nat.mul_le_mul_left _ fit
    _ ≤ _ := mean.trans <| by
      rw [Nat.mul_assoc 9 K H.mass]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ retained)
  obtain ⟨v,vFit',q,qFit',out,outSimple,outFree,lower,upper,outCaps,_⟩ :=
    exists_output_caps_from_compatible_path_block (half := true) (C := 9 * K)
      H.paths cleanSimple cleanFree caps vPos qPos (Nat.mul_pos (by decide) (Nat.pos_of_mul_pos_right productPos))
      (vFit.trans nFit) (qFit.trans pFit) (Nat.pos_of_mul_pos_left productPos) (hUpper.trans gUpper)
      (lift vFit nMean) (lift qFit pMean)
  exact ⟨v,vFit',q,qFit',out,outSimple,outFree,
    by
      change F.mass ≤ _
      simpa only [← Nat.mul_assoc] using lower,upper,outCaps⟩


private theorem reachable_of_no_component_cut {V : Type*} {G : SimpleGraph V} {root a b : V}
    (isolated : ∀ v, ¬ G.Adj root v)
    (noCut : ¬ ∃ c d : G.ConnectedComponent, c ≠ d ∧ root ∉ c.supp ∧ root ∉ d.supp)
    (aOff : a ≠ root) (bOff : b ≠ root) : G.Reachable a b := by
  by_contra! unreachable
  have away {v : V} (off : v ≠ root) : root ∉ (G.connectedComponentMk v).supp := by
    intro inside
    have vInside : v ∈ (G.connectedComponentMk v).supp := ((G.connectedComponentMk v).mem_supp_iff v).mpr rfl
    exact off (eq_of_mem_component_of_isolated _ isolated inside vInside).symm
  exact noCut ⟨G.connectedComponentMk a, G.connectedComponentMk b,
    fun same => unreachable (SimpleGraph.ConnectedComponent.eq.mp same), away aOff, away bOff⟩

private theorem omitIncidenceRow_isolated {n p : ℕ} (paths : Fin p → List (Fin n)) (r : Fin p) :
    ∀ w, ¬ (pathIncidenceGraph (omitIncidenceRow paths r)).Adj (.inl r) w := by
  rintro (i|v) <;> simp [pathIncidenceGraph, omitIncidenceRow]

private theorem omitIncidenceVertex_isolated {n p : ℕ} (paths : Fin p → List (Fin n)) (v : Fin n) :
    ∀ w, ¬ (pathIncidenceGraph (omitIncidenceVertex paths v)).Adj (.inr v) w := by
  rintro (i|w) <;> simp [pathIncidenceGraph, omitIncidenceVertex]

/-- After deleting a row with no proper incidence cut, every pair of
other endpoints still lies in one incidence component. -/
theorem reachable_omitIncidenceRow_of_no_proper_cut {n p : ℕ} {paths : Fin p → List (Fin n)}
    (noCut : ¬ HasProperIncidenceCut paths) (r : Fin p) {a b : Fin p ⊕ Fin n}
    (aOff : a ≠ .inl r) (bOff : b ≠ .inl r) :
    (pathIncidenceGraph (omitIncidenceRow paths r)).Reachable a b :=
  reachable_of_no_component_cut (omitIncidenceRow_isolated paths r)
    (fun cut => noCut (Or.inl ⟨r,cut⟩)) aOff bOff

/-- After deleting a vertex with no proper incidence cut, every pair of
other endpoints still lies in one incidence component. -/
theorem reachable_omitIncidenceVertex_of_no_proper_cut {n p : ℕ} {paths : Fin p → List (Fin n)}
    (noCut : ¬ HasProperIncidenceCut paths) (v : Fin n) {a b : Fin p ⊕ Fin n}
    (aOff : a ≠ .inr v) (bOff : b ≠ .inr v) :
    (pathIncidenceGraph (omitIncidenceVertex paths v)).Reachable a b :=
  reachable_of_no_component_cut (omitIncidenceVertex_isolated paths v)
    (fun cut => noCut (Or.inr ⟨v,cut⟩)) aOff bOff

/-- A nontrivial terminal block has no leaf. Each occupied cell has
another occupied cell on its row and another at its vertex. -/
theorem OrderedIncidenceFamily.IsTerminal.hasIncidenceNeighbors {F : OrderedIncidenceFamily} {k : ℕ}
    (terminal : F.IsTerminal k) :
    HasIncidenceNeighbors (pieceIncidences F.paths univ) := by
  classical
  have : Nontrivial (Fin F.vertices) := Fin.nontrivial_iff_two_le.mpr terminal.1
  have : Nontrivial (Fin F.rows) := Fin.nontrivial_iff_two_le.mpr terminal.2.1
  have noCut := terminal.2.2.2.2.2
  rintro ⟨i,v⟩ _
  constructor
  · by_contra! none
    have isolated : ∀ w, ¬ (pathIncidenceGraph (omitIncidenceVertex F.paths v)).Adj (.inl i) w := by
      rintro (j|w) adjacent
      · exact adjacent
      · have retained : w ∈ omitIncidenceVertex F.paths v i := adjacent
        simp only [omitIncidenceVertex,List.mem_filter,decide_eq_true_eq] at retained
        exact none w retained.2 (mem_pieceIncidences.mpr ⟨mem_univ _,retained.1⟩)
    obtain ⟨j,ne⟩ := exists_ne i
    obtain ⟨walk⟩ := reachable_omitIncidenceVertex_of_no_proper_cut noCut v
      (a := Sum.inl i) (b := Sum.inl j) (by simp) (by simp)
    cases walk with
    | nil => exact ne rfl
    | cons h _ => exact isolated _ h
  · by_contra! none
    have isolated : ∀ w, ¬ (pathIncidenceGraph (omitIncidenceRow F.paths i)).Adj (.inr v) w := by
      rintro (j|w) adjacent
      · have retained : v ∈ omitIncidenceRow F.paths i j := adjacent
        by_cases same : j = i
        · simp [omitIncidenceRow,same] at retained
        · rw [omitIncidenceRow,ite_eq_right same] at retained
          exact none j same (mem_pieceIncidences.mpr ⟨mem_univ _,retained⟩)
      · exact adjacent
    obtain ⟨w,ne⟩ := exists_ne v
    obtain ⟨walk⟩ := reachable_omitIncidenceRow_of_no_proper_cut noCut i
      (a := Sum.inr v) (b := Sum.inr w) (by simp) (by simp)
    cases walk with
    | nil => exact ne rfl
    | cons h _ => exact isolated _ h


/-- Every occupied incidence of a nontrivial terminal block lies on
a cycle of its undirected incidence graph. -/
theorem OrderedIncidenceFamily.IsTerminal.incidence_cycle {F : OrderedIncidenceFamily} {k : ℕ}
    (terminal : F.IsTerminal k) {i : Fin F.rows} {v : Fin F.vertices} (present : v ∈ F.paths i) :
    let graph := pathIncidenceGraph F.paths
    ∃ (a : Fin F.rows ⊕ Fin F.vertices) (cycle : graph.Walk a a), cycle.IsCycle ∧
      s(Sum.inl i, Sum.inr v) ∈ cycle.edges := by
  let graph := pathIncidenceGraph F.paths
  let without := graph.deleteEdges {s(Sum.inl i, Sum.inr v)}
  have occupied : (i,v) ∈ pieceIncidences F.paths univ :=
    mem_pieceIncidences.mpr ⟨mem_univ i,present⟩
  obtain ⟨w,ne,other⟩ := (terminal.hasIncidenceNeighbors _ occupied).1
  have adjacent : without.Adj (.inl i) (.inr w) := SimpleGraph.deleteEdges_adj.mpr
    ⟨(mem_pieceIncidences.mp other).2,by simp [ne]⟩
  have omitLe : pathIncidenceGraph (omitIncidenceRow F.paths i) ≤ without := by
    rintro (j|u) (l|z) he
    · exact he.elim
    · have kept : z ∈ omitIncidenceRow F.paths i j := he
      by_cases same : j = i
      · simp [omitIncidenceRow,same] at kept
      · refine SimpleGraph.deleteEdges_adj.mpr ⟨?_,by simp [same]⟩
        change z ∈ F.paths j
        simpa [omitIncidenceRow,same] using kept
    · apply SimpleGraph.Adj.symm
      have kept : u ∈ omitIncidenceRow F.paths i l := he
      by_cases same : l = i
      · simp [omitIncidenceRow,same] at kept
      · refine SimpleGraph.deleteEdges_adj.mpr ⟨?_,by simp [same]⟩
        change u ∈ F.paths l
        simpa [omitIncidenceRow,same] using kept
    · exact he.elim
  have reach := reachable_omitIncidenceRow_of_no_proper_cut terminal.2.2.2.2.2 i
    (a := Sum.inr w) (b := Sum.inr v) (by simp) (by simp)
  exact SimpleGraph.adj_and_reachable_delete_edges_iff_exists_cycle.mp
    ⟨present,adjacent.reachable.trans (reach.mono omitLe)⟩

end OnlineReachabilityPreservers
