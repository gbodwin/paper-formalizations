import OnlineReachabilityPreservers.FrozenCappedRectangle
import OnlineReachabilityPreservers.FrozenMatchedPartners

/-! Keep every width-block vertex when the retained vertex support fits. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex

/-- At the original dense widths, a repaired subsystem on at most half
the original vertex budget can keep all vertex pieces. A single
quadratic trim of the paths suffices with five twelfths of the mass. -/
theorem regularization_list_frozen_after_dense_width_trims_of_few_vertices {V I : Type*}
    [LinearOrder V] [Fintype V] [LinearOrder I] [Fintype I] {half : Bool} {k n p M : ℕ}
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k (listRegularizedPaths paths (4*M/n) (4*M/p)))
    (hn : 0<n) (hp : 0<p) (dense : 8*n≤M) (long : 8*p≤M)
    (small : 2*Fintype.card V≤n) (rows : Fintype.card I≤p)
    (upper : (∑ i, (paths i).length)≤M) (lower : 5*M≤12*(∑ i, (paths i).length)) :
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M≤288*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let K := ∑ i, (paths i).length
  let D := 4*M/n
  let L := 4*M/p
  let W := ListVertexBlockIndex paths D
  let J := ListBlockIndex (splitListVertices paths D) L
  let pieces : J → List W := listRegularizedPaths paths D L
  have vertexDense : n≤M := by omega
  have rowDense : p≤M := by omega
  obtain ⟨dPos,_,_⟩ := four_average_width hn vertexDense
  obtain ⟨lPos,_,_⟩ := four_average_width hp rowDense
  have mPos := hn.trans_le vertexDense
  have vCount : Fintype.card W≤Fintype.card V+K/D := (regularization_list_counts paths simple dPos lPos).1
  have vQuotient : 31*(M/D)≤8*n := large_average_width_budget hn dense
  have vMass : K/D≤M/D := Nat.div_le_div_right upper
  have fitV : Fintype.card W≤n := by omega
  obtain ⟨mass,length,degree⟩ := regularization_list_mass_caps paths simple D L dPos lPos
  change (∑ i, (pieces i).length)=K at mass
  obtain ⟨_,fullI,_,_,filledI,restI⟩ := listRegularizedPaths_full_block_profiles paths simple dPos lPos
  have pieceSimple (i : J) : (pieces i).Nodup := listRegularizedPaths_simple paths simple D L i
  have widthRoom {q : ℕ} (positive : 0<q) (large : 8*q≤M) : 31*M≤8*((4*M/q)*q) := by
    have floor := four_average_width_product positive (M := M)
    omega
  have roomD : 31*M≤8*(D*n) := widthRoom hn dense
  have roomL : 31*M≤8*(L*p) := widthRoom hp long
  have pathRoom : (∑ i, (pieces i).length)≤L*p := mass.trans_le (upper.trans (by omega))
  obtain ⟨B,fitB,charged⟩ := trim_full_weight_blocks_quadratic (fun i : J => (pieces i).length)
    fullI lPos filledI (restI.trans_le rows) pathRoom
  rw [mass] at charged
  let loss := ∑ i ∈ univ \ B, (pieces i).length
  let kept := ∑ i ∈ B, (pieces i).length
  have account : loss+kept=K := (sum_sdiff (subset_univ B)).trans mass
  have rAccount : (loss:ℝ)+kept=K := by exact_mod_cast account
  have rLoss : (loss:ℝ)≤(K:ℝ)^2/(4*((L*p:ℕ):ℝ)) := by
    apply (le_div_iff₀ (by positivity : 0<4*((L*p:ℕ):ℝ))).mpr
    rw [mul_comm]
    exact_mod_cast charged
  have feeV : (M:ℝ)/(4*(n:ℝ))*(Fintype.card W:ℝ)≤
      (M:ℝ)/(4*(n:ℝ))*((Fintype.card V+K/D:ℕ):ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr vCount) (by positivity)
  have feeP : (M:ℝ)/(4*(p:ℝ))*(B.card:ℝ)≤(M:ℝ)/4 := calc
    _ ≤ (M:ℝ)/(4*(p:ℝ))*(p:ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr fitB) (by positivity)
    _ = _ := by
      have nonzero : (p:ℝ)≠0 := by exact_mod_cast hp.ne'
      field_simp [nonzero]
  have resource := dense_frozen_crop_pays_small_vertex_support mPos hn upper lower small roomD roomL
  change (M:ℝ)/288≤(K:ℝ)-(K:ℝ)^2/(4*((L*p:ℕ):ℝ))-(M:ℝ)/4-
    (M:ℝ)/(4*(n:ℝ))*((Fintype.card V+K/D:ℕ):ℝ) at resource
  have keepBound :
      (M:ℝ)/288+(M:ℝ)/(4*(n:ℝ))*Fintype.card W+(M:ℝ)/(4*(p:ℝ))*B.card≤(kept:ℝ) := by
    linarith only [rAccount,rLoss,feeV,feeP,resource]
  refine regularization_list_frozen_of_capped_rectangle (half := half) pieces pieceSimple allowed
    hn hp vertexDense rowDense (by decide) length degree (mass.trans_le upper)
    univ B (by simpa only [card_univ] using fitV) fitB ?_
  have counted : (∑ i ∈ B, (pieces i).toFinset.card)=kept :=
    sum_congr rfl fun i _ => List.toFinset_card_of_nodup (pieceSimple i)
  simp only [card_univ,inter_univ,Nat.cast_ofNat]
  change (M:ℝ)/288+(M:ℝ)/(4*(n:ℝ))*Fintype.card W+(M:ℝ)/(4*(p:ℝ))*B.card≤
    ((∑ i ∈ B, (pieces i).toFinset.card : ℕ):ℝ)
  rw [counted]
  exact keepBound

end OnlineReachabilityPreservers
