import OnlineReachabilityPreservers.TerraceCharge

/-! A positive margin on a small support yields a fitting block.
For a large support, pay for a quadratic trim instead. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Terrace
open Finset SharedBins
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [LinearOrder I] [Fintype I] [LinearOrder V] [Fintype V]
  {n p k M : ℕ}

theorem fitting (rows : I → List V) (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) k)
    (hn : 0 < n) (hp : 0 < p) (high : 8*n < M) (long : p ≤ M)
    (cnt : Fintype.card I ≤ p) (cap : ∀ i, (rows i).length ≤ 4*M/p)
    (upper : (∑ i, (rows i).length) ≤ M)
    (room : Fintype.card V + (∑ i, (rows i).length)/(4*M/n) ≤ n)
    (margin : fee M n*Fintype.card V + fee M p*Fintype.card I <
      7*((∑ i, (rows i).length : ℕ):ℝ)/8) : Result n p k M := by
  let D := 4*M/n
  let W := ListVertexBlockIndex rows D
  let out := splitListVertices rows D
  have pos : 0 < D := (four_average_width hn (M := M) (by omega)).1
  have fit : Fintype.card W ≤ n :=
    (regularization_list_counts rows ss pos (L := 1) (by decide)).1.trans room
  have nd (i) : (out i).Nodup := splitListVertices_simple rows D i (ss i)
  have ok : BridgeFree (Before out) k := free.split_list_vertices_any (·.fst)
    (fun {i _ _} h => splitListVertices_step (ss i) h)
  have len (i) : (out i).length ≤ 4*M/p := (splitListVertices_length rows D i).le.trans (cap i)
  have degree (w : W) : (occurrences (fun i => (out i).toFinset) w).card ≤ D := by
    simpa only [out,splitListVertices_toFinset] using splitVertices_degree (fun i => (rows i).toFinset) pos w
  have eq : (∑ i, (out i).length) = ∑ i, (rows i).length :=
    sum_congr rfl fun i _ => splitListVertices_length rows D i
  have good : fee M n*(univ : Finset W).card + fee M p*(univ : Finset I).card <
      ((∑ i, ((out i).toFinset ∩ univ).card : ℕ):ℝ) := by
    have f : 0 ≤ fee M n := by unfold fee; positivity
    have bill := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr
      (regularization_list_counts rows ss pos (L := 1) (by decide)).1) f
    rw [Nat.cast_add,mul_add] at bill
    have loss := copies (K := ∑ i, (rows i).length) hn high
    simp only [card_univ,inter_univ,List.toFinset_card_of_nodup (nd _),eq]
    change fee M n*Fintype.card (ListVertexBlockIndex rows D) + _ < _
    unfold D at *
    linarith [Nat.cast_nonneg (α := ℝ) (∑ i, (rows i).length)]
  obtain ⟨v,hv,t,ht,z,s,g,l,u,b⟩ :=
    regularization_list_frozen_of_positive_capped_rectangle (half := false) out nd ok
      hn hp (by omega) long len degree (eq.trans_le upper) univ univ
      (by rwa [card_univ]) (by rwa [card_univ]) good
  exact ⟨v,hv,t,ht,z,s,g,l.trans (Nat.mul_le_mul_right _ (by decide)),u,b⟩

theorem support (rows : I → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) k)
    (hn : 0 < n) (hp : 0 < p) (high : 8*n < M) (long : p ≤ M)
    (cnt : Fintype.card I ≤ p) (cap : ∀ i, (rows i).length ≤ 4*M/p)
    (upper : (∑ i, (rows i).length) ≤ M)
    (margin : fee M n*(activeListVertices rows).card + fee M p*Fintype.card I <
      7*((∑ i, (rows i).length : ℕ):ℝ)/8) : Result n p k M := by
  rcases le_or_gt (8*M) (15*∑ i, (rows i).length) with big|small
  · obtain ⟨v,hv,t,ht,z,s,g,l,u,b⟩ :=
      regularization_list_frozen_of_length_capped_mass (half := false) rows ss free (by simp)
        hn hp (by omega) long cnt cap upper big
    exact ⟨v,hv,t,ht,z,s,g,l.trans (Nat.mul_le_mul_right _ (by decide)),u,b⟩
  rcases le_or_gt ((activeListVertices rows).card + (∑ i, (rows i).length)/(4*M/n)) n with fit|many
  · have count : Fintype.card (activeListIndices rows) ≤ Fintype.card I := by
      rw [Fintype.card_coe]
      exact card_le_univ _
    have same := activeListPaths_mass rows ss
    apply fitting (activeListPaths rows) (activeListPaths_simple rows ss)
      (activeListPaths_admissible (half := false) rows ss free) hn hp high long (count.trans cnt)
      (fun i => (activeListPaths_length rows ss i).le.trans (cap i.val)) (same.trans_le upper)
    · rwa [Fintype.card_coe,same]
    rw [Fintype.card_coe,same]
    exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast count)
      (by unfold fee; positivity))) margin
  exact regularization_list_frozen_of_length_capped_budget (half := false) rows ss free (by simp)
    hn hp (by omega) long cnt cap upper (by decide) (wide hn high many small margin)

end OnlineReachabilityPreservers.Terrace
