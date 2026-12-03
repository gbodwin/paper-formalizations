import OnlineReachabilityPreservers.CutConflictMatching
import OnlineReachabilityPreservers.FrozenDistinctCleaning
import OnlineReachabilityPreservers.HalfFiveSharedWidthCleaning

/-! Use one matching to measure the deletion loss for both width cuts. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex

local notation "Before" => SourceAudit.BeforeIn

/-- A path-cut conflict, or an original reverse-partner pair at a vertex
above the degree width. Edges are directed in parent arrival order. -/
def SharedWidthConflict {n p : ℕ} (paths : Fin p → List (Fin n)) (D L : ℕ)
    (a b : ListBlockIndex paths L × Fin n) : Prop :=
  let raw := splitListPaths paths L
  OppositeWidthConflict paths raw Sigma.fst a b ∨
    (a.2=b.2 ∧ D < (occurrences (fun i => (paths i).toFinset) a.2).card ∧
      a.2∈raw a.1 ∧ b.2∈raw b.1 ∧ LaterReversePartner paths a.2 a.1.fst b.1.fst)

private theorem SharedWidthConflict.endpoints {n p D L : ℕ} {paths : Fin p → List (Fin n)}
    {a b : ListBlockIndex paths L × Fin n} (edge : SharedWidthConflict paths D L a b) :
    a.2=b.2 ∧ a.2∈splitListPaths paths L a.1 ∧ b.2∈splitListPaths paths L b.1 := by
  rcases edge with cross | ⟨same,_,left,right,_⟩
  · exact ⟨cross.1,cross.left_mem,cross.right_mem⟩
  · exact ⟨same,left,right⟩

private theorem SharedWidthConflict.partner {n p D L : ℕ} {paths : Fin p → List (Fin n)}
    (simple : ∀ i, (paths i).Nodup) {a b : ListBlockIndex paths L × Fin n}
    (edge : SharedWidthConflict paths D L a b) : LaterReversePartner paths a.2 a.1.fst b.1.fst := by
  rcases edge with cross | heavy
  · exact cross.partner (fun {i _ _} =>
      listBefore_of_sublist (paths := fun j : ListBlockIndex paths L => paths j.fst) (simple i.fst) List.filter_sublist)
  · exact heavy.2.2.2.2

/-- The shared-width cover is the vertex cover condition for the union
of the two kinds of conflict. -/
theorem sharedWidthIncidenceCover_iff {n p D L : ℕ} {paths : Fin p → List (Fin n)}
    {deleted : Finset (ListBlockIndex paths L × Fin n)} :
    SharedWidthIncidenceCover paths D L deleted ↔
      ∀ ⦃a b⦄, SharedWidthConflict paths D L a b → a∈deleted ∨ b∈deleted := by
  constructor
  · intro cover a b edge
    rcases edge with cross | heavy
    · exact cover.1 cross
    · rcases a with ⟨i,v⟩
      rcases b with ⟨j,w⟩
      obtain ⟨same,heavy,left,right,linked⟩ := heavy
      change v=w at same
      subst w
      exact cover.2 heavy left right linked
  · intro covers
    exact ⟨fun _ _ cross => covers (Or.inl cross),fun _ _ _ heavy left right linked =>
      covers (Or.inr ⟨rfl,heavy,left,right,linked⟩)⟩

/-- After selecting the path pieces, a matching certifies the minimum
number of occupied deletions needed to cover both width conflicts. -/
theorem sharedWidth_cover_and_matching_on_rows {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 5) (D L : ℕ)
    (B : Finset (ListBlockIndex paths L)) :
    let raw := splitListPaths paths L
    let support := pieceIncidences raw B
    let outside := pieceIncidences raw univ \ support
    ∃ deleted ⊆ support, ∃ matching : Finset ((ListBlockIndex paths L × Fin n) × (ListBlockIndex paths L × Fin n)),
      deleted.card=matching.card ∧ CutMatching (SharedWidthConflict paths D L) support matching ∧
      SharedWidthIncidenceCover paths D L (deleted ∪ outside) ∧
      ∀ other, SharedWidthIncidenceCover paths D L (other ∪ outside) → deleted.card≤other.card := by
  let raw := splitListPaths paths L
  let support := pieceIncidences raw B
  let outside := pieceIncidences raw univ \ support
  have unique {a b c} (ab : SharedWidthConflict paths D L a b) (ac : SharedWidthConflict paths D L a c) : b=c := by
    have label := laterReversePartner_unique free (by decide) (ab.partner simple) (ac.partner simple)
    have vertex := ab.endpoints.1.symm.trans ac.endpoints.1
    have piece : b.1=c.1 := by
      by_contra different
      exact splitListPaths_disjoint different label ab.endpoints.2.2 (vertex.symm ▸ ac.endpoints.2.2)
    exact Prod.ext piece vertex
  obtain ⟨deleted,sub,matching,size,hits,matched⟩ :=
    exists_cut_cover_and_matching (SharedWidthConflict paths D L) (fun a => a.1.fst.val)
      (fun {_ _} e => (e.partner simple).1) (fun {_ _ _} => unique) support
  refine ⟨deleted,sub,matching,size,matched,sharedWidthIncidenceCover_iff.mpr ?_,?_⟩
  · intro a b edge
    by_cases left : a∈support
    · by_cases right : b∈support
      · exact (hits a left b right edge).imp (mem_union_left _) (mem_union_left _)
      · exact Or.inr (mem_union_right _ (mem_sdiff.mpr
          ⟨mem_pieceIncidences.mpr ⟨mem_univ _,edge.endpoints.2.2⟩,right⟩))
    · exact Or.inl (mem_union_right _ (mem_sdiff.mpr
        ⟨mem_pieceIncidences.mpr ⟨mem_univ _,edge.endpoints.2.1⟩,left⟩))
  · intro other covers
    rw [size]
    apply matched.card_le_cover other
    intro a onA b onB edge
    have inside {x} (on : x ∈ support) (hit : x∈other ∪ outside) : x∈other :=
      (mem_union.mp hit).elim id (fun bad => ((mem_sdiff.mp bad).2 on).elim)
    exact (sharedWidthIncidenceCover_iff.mp covers edge).imp (inside onA) (inside onB)

private theorem sharedWidth_matching_trim_mass {M K q p : ℕ}
    (positive : 0<M) (pathPos : 0<p) (pathBudget : q≤p) (large : 13*M≤24*K) (upper : K≤M) :
    (M:ℝ)/64 ≤ (K:ℝ)-(K:ℝ)^2/(12*(M:ℝ))-(M:ℝ)/4-((M:ℝ)/(4*(p:ℝ)))*(q:ℝ) := by
  have mp : 0<(M:ℝ) := by exact_mod_cast positive
  have low : (13/24)*(M:ℝ)≤(K:ℝ) := by
    have bound : 13*(M:ℝ)≤24*(K:ℝ) := by exact_mod_cast large
    linarith
  have high : (K:ℝ)≤(M:ℝ) := by exact_mod_cast upper
  have score := mul_nonneg (sub_nonneg.mpr low)
    (show 0≤12*(M:ℝ)-((K:ℝ)+(13/24)*(M:ℝ)) by linarith)
  have vertexFee : (K:ℝ)^2/(12*(M:ℝ)) ≤ (K:ℝ)-(M:ℝ)/2-(M:ℝ)/64 := by
    apply (div_le_iff₀ (by positivity : 0<12*(M:ℝ))).mpr
    nlinarith only [score,sq_nonneg (M:ℝ)]
  have pathFee : (M:ℝ)/(4*(p:ℝ))*(q:ℝ)≤(M:ℝ)/4 := calc
    _ ≤ (M:ℝ)/(4*(p:ℝ))*(p:ℝ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr pathBudget) (by positivity)
    _ = _ := by field_simp [show (p:ℝ)≠0 by exact_mod_cast pathPos.ne']
  linarith only [vertexFee,pathFee]

set_option maxHeartbeats 3000000 in
/-- Fit the row pieces first, then charge the single matching for both
cuts. If thirteen twenty-fourths of the original mass remain, the
original-average half-five caps hold with retention at least M/64. -/
theorem regularization_list_frozen_half_five_of_fitted_shared_width_matching {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (certificate : let M := ∑ i, (paths i).length
      let D := 4*M/n
      let L := 4*M/p
      let raw := splitListPaths paths L
      ∃ B : Finset (ListBlockIndex paths L), B.card≤p ∧
        ∀ matching, CutMatching (SharedWidthConflict paths D L) (pieceIncidences raw B) matching →
          13*M+24*matching.card≤24*∑ i ∈ B, (raw i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M≤64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  classical
  let M := ∑ i, (paths i).length
  let D := 4*M/n
  let L := 4*M/p
  let raw := splitListPaths paths L
  obtain ⟨B,fits,charge⟩ := certificate
  let support := pieceIncidences raw B
  let outside := pieceIncidences raw univ \ support
  obtain ⟨deleted,inside,matching,size,matched,cover,_⟩ :=
    sharedWidth_cover_and_matching_on_rows paths simple free D L B
  let rows (i : B) := erasePieceIncidences raw (deleted ∪ outside) i.val
  let pieces := splitListVertices rows D
  let K := ∑ i : B, (pieces i).length
  have rawSimple (i) : (raw i).Nodup := List.filter_sublist.nodup (simple i.fst)
  have count : support ∩ (deleted ∪ outside)=deleted := by
    apply subset_antisymm
    · intro a on
      obtain ⟨onSupport, onUnion⟩ := mem_inter.mp on
      exact (mem_union.mp onUnion).elim id (fun out => ((mem_sdiff.mp out).2 onSupport).elim)
    · exact fun a on => mem_inter.mpr ⟨inside on,mem_union_left _ on⟩
  have exactMass : K+deleted.card=∑ i ∈ B, (raw i).length := by
    have eq := erasePieceIncidences_mass_add_loss rawSimple B (deleted ∪ outside)
    change (∑ i ∈ B, (erasePieceIncidences raw (deleted ∪ outside) i).length)+
      (support ∩ (deleted ∪ outside)).card=∑ i ∈ B, (raw i).length at eq
    have keptMass : K=∑ i ∈ B, (erasePieceIncidences raw (deleted ∪ outside) i).length := by
      calc
        _ = ∑ i : B, (rows i).length :=
          sum_congr rfl (fun i _ => splitListVertices_length rows D i)
        _ = _ := by
          change ∑ i ∈ B.attach, (erasePieceIncidences raw (deleted ∪ outside) i.val).length = _
          exact sum_attach B (fun i => (erasePieceIncidences raw (deleted ∪ outside) i).length)
    rwa [count,← keptMass] at eq
  have paid := charge matching matched
  rw [← exactMass,size] at paid
  have enough : 13*M≤24*K := by omega
  have upper : K≤M := by
    calc
      K ≤ ∑ i ∈ B, (raw i).length := by omega
      _ ≤ ∑ i, (raw i).length := sum_le_sum_of_subset (subset_univ _)
      _ = M := splitListPaths_size paths simple L
  have rowSimple (i : B) : (rows i).Nodup :=
    (erasePieceIncidences_sublist raw _ _).nodup (rawSimple i.val)
  have pieceSimple (i : B) : (pieces i).Nodup := splitListVertices_simple rows D _ (rowSimple i)
  have allowed : HalfBridgeFree (Before pieces) 5 :=
    sharedWidthRepair_onRows_halfFree_of_cover paths simple free D L _ cover Subtype.val (fun _ _ h => h)
  have dPos : 0<D := (four_average_width hn dense).1
  have lPos : 0<L := (four_average_width hp long).1
  have lengths (i : B) : (pieces i).length≤L :=
    (splitListVertices_length rows D i).trans_le
      ((erasePieceIncidences_sublist raw _ _).length_le.trans (localPathBlock_length _ (simple i.val.fst) lPos _))
  have degrees (v : ListVertexBlockIndex rows D) : (occurrences (fun i => (pieces i).toFinset) v).card≤D := by
    rw [show (fun i => (pieces i).toFinset) = splitVertices (fun i => (rows i).toFinset) D from
      funext (splitListVertices_toFinset rows D)]
    exact splitVertices_degree _ dPos v
  obtain ⟨filled,full,remainder⟩ := splitListVertices_full_block_profile rows dPos
  have rest : (univ \ filled).card≤n := by simpa only [Fintype.card_fin] using remainder.le
  have rowsFit : Fintype.card B≤p := by simpa only [Fintype.card_coe] using fits
  exact regularization_list_frozen_trim_vertices_quadratic (half := true) (k := 5) (retention := 64)
    pieces pieceSimple allowed hn hp dense long (by decide) filled full rest rowsFit lengths degrees upper
    (sharedWidth_matching_trim_mass (hn.trans_le dense) hp rowsFit enough upper)

/-- The fitted matching criterion also gives a distinct nonempty witness
for distinct nonempty simple input. -/
theorem regularization_literal_frozen_half_five_of_fitted_shared_width_matching {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup) (free : HalfBridgeFree (Before paths) 5)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (certificate : let M := ∑ i, (paths i).length
      let D := 4*M/n
      let L := 4*M/p
      let raw := splitListPaths paths L
      ∃ B : Finset (ListBlockIndex paths L), B.card≤p ∧
        ∀ matching, CutMatching (SharedWidthConflict paths D L) (pieceIncidences raw B) matching →
          13*M+24*matching.card≤24*∑ i ∈ B, (raw i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M≤64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 64)
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_fitted_shared_width_matching
        paths (fun i => (valid i).2) free hn hp dense long certificate)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,lower,upper,caps⟩

end OnlineReachabilityPreservers
