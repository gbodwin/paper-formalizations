import OnlineReachabilityPreservers.IncidenceForbiddenComparisonDensity

/-! Short incidence connections certifying forbidden comparisons. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open SimpleGraph

private theorem incidence_cycle_bypass_vertex {V : Type*} {G : SimpleGraph V} {start a b c : V}
    {cycle : G.Walk start start} (simple : cycle.IsCycle)
    (first : s(b,a) ∈ cycle.edges) (last : s(b,c) ∈ cycle.edges) (distinct : a ≠ c) :
    ∃ p : G.Walk a c, p.length+2=cycle.length ∧ b∉p.support := by
  classical
  have bon : b∈cycle.support := cycle.fst_mem_support_of_mem_edges first
  let w := cycle.rotate b bon
  have good : w.IsCycle := simple.rotate bon
  have total : w.length=cycle.length := cycle.length_rotate b bon
  have atLeast := good.three_le_length
  have lengthT : w.tail.length=w.length-1 := w.length_tail
  have terminal : w.tail.penultimate = w.getVert (w.length-1) := by
    change w.tail.getVert (w.tail.length-1) = _
    rw [Walk.getVert_tail,lengthT,show w.length-1-1+1=w.length-1 by omega]
  have neighbor {x} (on : s(b,x)∈cycle.edges) : x=w.snd ∨ x=w.tail.penultimate := by
    have rotated : s(b,x)∈w.edges := (cycle.rotate_edges b bon).perm.mem_iff.mpr on
    obtain ⟨i,fit,edge⟩ := w.mk_mem_edges_iff_exists.mp rotated
    rcases Sym2.eq_iff.mp edge with ⟨root,other⟩ | ⟨other,root⟩
    · have zero : i=0 := ((good.getVert_endpoint_iff fit.le).mp root).resolve_right fit.ne
      subst i
      exact Or.inl other.symm
    · have endIndex : i+1=w.length := ((good.getVert_endpoint_iff fit).mp root).resolve_left (by omega)
      exact Or.inr (other.symm.trans (by rw [terminal,show i=w.length-1 by omega]))
  let middle := w.tail.dropLast
  have tailNonempty : ¬ w.tail.Nil := by
    intro empty
    have zero := Walk.length_eq_zero_iff.mpr empty
    omega
  have centralOutside : b ∉ middle.support := by
    have nodup := good.isPath_tail.support_nodup
    rw [← Walk.support_dropLast_concat tailNonempty] at nodup
    exact fun on => (List.nodup_append.mp nodup).2.2 b on b (List.mem_singleton_self b) rfl
  have len : middle.length+2=cycle.length := by
    rw [show middle.length=w.tail.dropLast.length from rfl,Walk.length_dropLast,lengthT]
    omega
  obtain ea | ea := neighbor first <;> obtain ec | ec := neighbor last
  · exact (distinct (ea.trans ec.symm)).elim
  · exact ⟨middle.copy ea.symm ec.symm,by simpa only [Walk.length_copy,Walk.support_copy] using And.intro len centralOutside⟩
  · exact ⟨middle.reverse.copy ea.symm ec.symm,by simpa only [Walk.length_copy,Walk.length_reverse,Walk.support_copy,
      Walk.support_reverse,List.mem_reverse] using And.intro len centralOutside⟩
  · exact (distinct (ea.trans ec.symm)).elim
local notation "Before" => SourceAudit.BeforeIn

/-- If a comparison would create a forbidden bridge at one row, its two
endpoints were already connected through other rows by a short walk. -/
theorem forbiddenAddedComparison_exists_short_other_row_walk {I V : Type*} [LinearOrder I] [DecidableEq V]
    {rows : I → List V} {half : Bool} {k : ℕ} {i : I} {u v : V}
    (free : localOrderAdmissible half k rows) (different : u ≠ v)
    (forbidden : forbiddenAddedComparison half k rows i u v) :
    ∃ w : (pathIncidenceGraph rows).Walk (.inr u) (.inr v), w.length+2≤2*k ∧ .inl i ∉ w.support := by
  classical
  let updated := Function.update rows i [u,v]
  have here : updated i = [u,v] := Function.update_self _ _ _
  have same {j : I} (off : j ≠ i) : updated j = rows j := Function.update_of_ne off _ _
  have newPair : Before updated i u v := by
    simp [SourceAudit.BeforeIn,here,different]
  have onlyPair {a b : V} (step : Before updated i a b) : a=u ∧ b=v := by
    have am : a = u ∨ a = v := by simpa [here] using step.1
    have bm : b = u ∨ b = v := by simpa [here] using step.2.1
    rcases am with rfl | rfl <;> rcases bm with rfl | rfl
    · exact (listBefore_ne step rfl).elim
    · exact ⟨rfl,rfl⟩
    · exact (newPair.2.2.asymm step.2.2).elim
    · exact (listBefore_ne step rfl).elim
  have violated : ¬ localOrderAdmissible half k updated := fun legal =>
    ((localOrderAdmissible_single_row_replacement_iff i free (fun _ => same)).mp legal u v newPair) forbidden
  have obtainBad : ∃ d, d+2≤k ∧ ∃ b : Bridge (Before updated) d, half=false ∨ b.arc (Fin.last d)<b.river := by
    by_contra none
    apply violated
    cases half
    · exact fun d fits => ⟨fun b => none ⟨d,fits,b,Or.inl rfl⟩⟩
    · exact fun d fits b earlier => none ⟨d,fits,b,Or.inr earlier⟩
  obtain ⟨d,fits,b,mode⟩ := obtainBad
  obtain ⟨cycle,simple,length,arcs,riverFirst,riverLast⟩ := b.exists_incidence_cycle_with_steps
  have changedEdges : s(Sum.inl i,Sum.inr u) ∈ cycle.edges ∧ s(Sum.inl i,Sum.inr v) ∈ cycle.edges := by
    by_cases river : b.river=i
    · obtain ⟨first,last⟩ := onlyPair (river ▸ b.riverStep)
      exact ⟨river ▸ first ▸ riverFirst,river ▸ last ▸ riverLast⟩
    by_cases cross : ∃ a, b.arc a=i
    · obtain ⟨a,on⟩ := cross
      obtain ⟨first,last⟩ := onlyPair (on ▸ b.arcStep a)
      exact ⟨on ▸ first ▸ (arcs a).1,on ▸ last ▸ (arcs a).2⟩
    have oldStep {r a c} (off : r≠i) (step : Before updated r a c) : Before rows r a c := by
      simpa only [SourceAudit.BeforeIn,same off] using step
    let old : Bridge (Before rows) d := {b with
      riverStep := oldStep river b.riverStep
      arcStep := fun a => oldStep (fun on => cross ⟨a,on⟩) (b.arcStep a)}
    cases half
    · exact ((free fits).false old).elim
    · exact (free fits old (by simpa only [Bool.true_eq_false,false_or] using mode)).elim
  obtain ⟨p,len,avoids⟩ := incidence_cycle_bypass_vertex simple changedEdges.1 changedEdges.2 (Sum.inr_injective.ne different)
  have edgesInOriginal (e : Sym2 (I ⊕ V)) (has : e∈p.edges) : e∈(pathIncidenceGraph rows).edgeSet := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      have aOn := p.fst_mem_support_of_mem_edges has
      have bOn := p.snd_mem_support_of_mem_edges has
      have aAway : a ≠ Sum.inl i := fun eq => avoids (eq ▸ aOn)
      have bAway : b ≠ Sum.inl i := fun eq => avoids (eq ▸ bOn)
      have incident := (SimpleGraph.mem_edgeSet (G := pathIncidenceGraph updated)).mp (p.edges_subset_edgeSet has)
      apply (SimpleGraph.mem_edgeSet (G := pathIncidenceGraph rows)).mpr
      cases a with
      | inl j =>
        cases b with
        | inl r => exact incident
        | inr y =>
          change y ∈ updated j at incident
          change y ∈ rows j
          exact (same (fun eq => aAway (congrArg Sum.inl eq))) ▸ incident
      | inr y =>
        cases b with
        | inl j =>
          change y ∈ updated j at incident
          change y ∈ rows j
          exact (same (fun eq => bAway (congrArg Sum.inl eq))) ▸ incident
        | inr z => exact incident
  exact ⟨p.transfer (pathIncidenceGraph rows) edgesInOriginal,
    by rw [Walk.length_transfer,len,length]; omega,
    by rwa [Walk.support_transfer]⟩

/-- Two selected ranks are adjacent when their distinct labels are linked
by a short incidence walk avoiding the selected row. -/
def rowAvoidingShortConnectionGraph {m n p : ℕ} (k : ℕ) (rows : Fin p → List (Fin n))
    (i : Fin p) (label : Fin m ↪ Fin n) : SimpleGraph (Fin m) where
  Adj a b := a ≠ b ∧ ∃ w : (pathIncidenceGraph rows).Walk (.inr (label a)) (.inr (label b)),
    w.length+2≤2*k ∧ .inl i ∉ w.support
  symm := ⟨fun _ _ ⟨apart,w,short,avoids⟩ => ⟨apart.symm,w.reverse,by simpa using short,by simpa using avoids⟩⟩
  loopless := ⟨fun a edge => edge.1 rfl⟩

/-- The unordered pairs connected by a short walk after excluding one row. -/
noncomputable def rowAvoidingShortPairs {m n p : ℕ} (k : ℕ) (rows : Fin p → List (Fin n))
    (i : Fin p) (label : Fin m ↪ Fin n) : Finset (Sym2 (Fin m)) := by
  classical
  exact (rowAvoidingShortConnectionGraph k rows i label).edgeFinset

/-- Every forbidden forward pair has a short connection through other rows. -/
theorem forbiddenForwardPairs_subset_rowAvoidingShortPairs {m n p k : ℕ} {half : Bool}
    {rows : Fin p → List (Fin n)} (i : Fin p) (label : Fin m ↪ Fin n)
    (free : localOrderAdmissible half k rows) :
    forbiddenForwardPairs half k rows i label ⊆ rowAvoidingShortPairs k rows i label := by
  classical
  have ordered {a b : Fin m} (earlier : a < b) (inside : s(a,b) ∈ forbiddenForwardPairs half k rows i label) :
      s(a,b) ∈ rowAvoidingShortPairs k rows i label := by
    have forbidden := (mem_forbiddenForwardPairs i label earlier).mp inside
    have walk := forbiddenAddedComparison_exists_short_other_row_walk free (label.injective.ne earlier.ne) forbidden
    exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet (G := rowAvoidingShortConnectionGraph k rows i label)).mpr
      ⟨earlier.ne,walk⟩)
  intro e inside
  induction e using Sym2.inductionOn with
  | _ a b =>
    by_cases equal : a=b
    · subst b
      have legal : s(a,a) ∈ ((permittedRowComparisonGraph half k rows i label)ᶜ).edgeSet :=
        SimpleGraph.mem_edgeFinset.mp inside
      have adjacent := (SimpleGraph.mem_edgeSet (G := (permittedRowComparisonGraph half k rows i label)ᶜ)).mp legal
      exact (adjacent.ne rfl).elim
    rcases lt_or_gt_of_ne equal with earlier | later
    · exact ordered earlier inside
    · rw [Sym2.eq_swap] at inside ⊢
      exact ordered later inside

/-- The Turán lower bound on forbidden pairs also bounds the number of
short connections between selected labels using only other rows. -/
theorem rowAvoidingShortPairs_lower {m n p k : ℕ} {half : Bool}
    {rows : Fin p → List (Fin n)} (i : Fin p) (label : Fin m ↪ Fin n)
    (free : localOrderAdmissible half k rows)
    (clique : (permittedRowComparisonGraph half k rows i label).CliqueFree ((rows i).length+1)) :
    m.choose 2 ≤ (rowAvoidingShortPairs k rows i label).card + turanNumber m (rows i).length :=
  (forbidden_forward_comparisons_lower i label clique).trans
    (Nat.add_le_add_right (Finset.card_le_card (forbiddenForwardPairs_subset_rowAvoidingShortPairs i label free)) _)

end OnlineReachabilityPreservers
