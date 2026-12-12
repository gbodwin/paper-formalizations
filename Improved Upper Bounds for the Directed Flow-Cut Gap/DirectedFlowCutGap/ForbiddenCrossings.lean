import DirectedFlowCutGap.ForbiddenComponents

/-! Only the surviving arcs between strongly connected components
can increase the two-forest bound. -/
namespace DirectedFlowCutGap.ForbiddenCrossings
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalExactEdgeOracle (Edge)
open ForbiddenReach (keep Covers)
open ProtectedForest (Goes widen)
open ForbiddenComponents (root paths inside same reroute compress)
open ForbiddenReduction (reduce reduce_spec)
variable {n : ℕ}

noncomputable section
open Classical

def crossing (A : Adjacency n) (B : Finset (Edge n)) :=
  let R := reduce A B
  R \ inside (graph A) R

def classes (A : Adjacency n) (B : Finset (Edge n)) :=
  (Finset.univ.filter fun s => s = root (keep (graph A) (reduce A B)) s).card

theorem count (A : Adjacency n) (B : Finset (Edge n)) :
    (reduce A B).card + 2 * classes A B ≤ 2*n + (crossing A B).card := by
  let R := reduce A B
  let I := inside (graph A) R
  let J := crossing A B
  let r := root (keep (graph A) R)
  obtain ⟨C,sub,len,cover⟩ := compress (graph A) R
  have contained : C ∪ J ⊆ R :=
    Finset.union_subset (sub.trans (Finset.filter_subset _ _)) Finset.sdiff_subset
  have routes : Covers (graph A) R (C ∪ J) := by
    intro s t adj h
    by_cases internalArc : (s,t) ∈ I
    · exact widen Finset.subset_union_left (cover s t adj internalArc)
    · have left : (s,t) ∈ J := Finset.mem_sdiff.mpr ⟨h,internalArc⟩
      exact ⟨.cons ⟨adj,Finset.mem_union_right _ left⟩ (.refl _)⟩
  have total : R.card ≤ C.card + J.card :=
    (Finset.card_le_card (MinimalForbiddenCover.minimal A B _ contained routes)).trans
      (Finset.card_union_le ..)
  have balance : classes A B + (Finset.univ.filter fun s => s ≠ r s).card = n := by
    simpa only [classes,r,R,Finset.card_univ,Fintype.card_fin,ne_eq] using
      (Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun s => s = r s))
  change C.card ≤ 2*(Finset.univ.filter fun s => s ≠ r s).card at len
  change R.card + 2*classes A B ≤ 2*n + J.card
  omega

def Returns (A : Adjacency n) (B : Finset (Edge n)) : Prop :=
  ∀ s t, (keep (graph A) B).Adj s t → Goes (keep (graph A) B) t s

theorem no_crossing {A : Adjacency n} {B : Finset (Edge n)}
    (returns : Returns A B) : crossing A B = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  rintro ⟨s,t⟩ he
  obtain ⟨present,external⟩ := Finset.mem_sdiff.mp he
  obtain ⟨sub,cover⟩ := reduce_spec A B
  obtain ⟨orig,edge⟩ := Finset.mem_inter.mp (sub present)
  have adj := (mem_graphEdges _ _).mp edge
  have back := reroute cover (returns s t ⟨adj,orig⟩)
  exact external (Finset.mem_filter.mpr ⟨present,
    same (cover s t adj orig) back⟩)

theorem sparse {A : Adjacency n} {B : Finset (Edge n)}
    (few : (crossing A B).card ≤ 2 * classes A B) : (reduce A B).card ≤ 2*n := by
  have h := count A B
  omega

theorem of_returns {A : Adjacency n} {B : Finset (Edge n)}
    (returns : Returns A B) : (reduce A B).card ≤ 2*n := by
  apply sparse
  rw [no_crossing returns,Finset.card_empty]
  exact Nat.zero_le _

end
end DirectedFlowCutGap.ForbiddenCrossings
