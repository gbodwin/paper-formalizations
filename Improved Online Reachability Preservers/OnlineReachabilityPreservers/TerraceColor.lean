import OnlineReachabilityPreservers.TerraceSupport

/-! Color one group at a time. The occupied vertex set can only shrink. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Terrace
open Finset SharedBins
variable {n p M q k : ℕ} {I : Type*} [LinearOrder I] [Fintype I]

theorem colored (rows : I → List (Fin n))
    (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (SourceAudit.BeforeIn rows) k)
    (hn : 0 < n) (hp : 0 < p) (dense : 8*n < M) (long : 8*p < M)
    (pos : 0 < q) (room : Fintype.card I*q ≤ p)
    (capRow : ∀ i, (rows i).length ≤ q*(4*M/p))
    (upper : (∑ i, (rows i).length) ≤ M)
    (margin : fee M n*(activeListVertices rows).card + fee M p*(Fintype.card I*q : ℕ) <
      63*((∑ i, (rows i).length : ℕ):ℝ)/80) : Result n p k M := by
  let L := 4*M/p
  have width : 30 ≤ L := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  let X (i : I) := (rows i).toFinset
  obtain ⟨f,Y,sub,_,cap,pay⟩ := SharedBins.quota X univ pos width
  let cut i := (rows i).filter fun v => decide (v ∈ Y i)
  have part (i) : (cut i).Sublist (rows i) := List.filter_sublist
  have nd (i) : (cut i).Nodup := (part i).nodup (ss i)
  have valid : localOrderAdmissible false k cut :=
    free.split_list_vertices_any id (fun {i _ _} s => listBefore_of_sublist (ss i) (part i) s)
  have eq (i) : (cut i).toFinset = Y i := by
    ext x
    simp only [cut,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun m => ⟨List.mem_toFinset.mp (sub i m),m⟩⟩
  let pieces := partitionListPaths cut f
  have simple (j) : (pieces j).Nodup := List.filter_sublist.nodup (nd (ofLex j).1)
  have lengths (j) : (pieces j).length ≤ L := by
    let i := (ofLex j).1
    let b := (ofLex j).2
    have same : (pieces j).toFinset = (Y i).filter fun v => f v = b := by
      rw [← eq]
      ext v
      simp [pieces,partitionListPaths,i,b]
    rw [← List.toFinset_card_of_nodup (simple j),same]
    exact cap i b
  have total : (∑ j, (pieces j).length) = ∑ i, (Y i).card := by
    rw [partitionListPaths_mass cut f nd]
    exact sum_congr rfl fun i _ => by rw [← eq,List.toFinset_card_of_nodup (nd i)]
  have fit : Fintype.card (I ×ₗ Fin q) = Fintype.card I*q := by
    rw [Fintype.card_lex,Fintype.card_prod,Fintype.card_fin]
  have le : (∑ j, (pieces j).length) ≤ M := by
    rw [partitionListPaths_mass cut f nd]
    exact (sum_le_sum fun i _ => (part i).length_le).trans upper
  have subV : activeListVertices pieces ⊆ activeListVertices rows := by
    intro v h
    obtain ⟨j,_,m⟩ := mem_biUnion.mp h
    have subPath : (pieces j).Sublist (cut (ofLex j).1) := List.filter_sublist
    exact mem_biUnion.mpr ⟨_,mem_univ _,List.mem_toFinset.mpr
      ((part _).subset (subPath.subset (List.mem_toFinset.mp m)))⟩
  have h : score X univ (q*L) = ∑ i, (rows i).length := by
    unfold score X
    exact sum_congr rfl fun i _ => by rw [List.toFinset_card_of_nodup (ss i),min_eq_right (capRow i)]
  rw [h,← total] at pay
  apply support pieces simple (partitionListPaths_admissible cut f nd valid)
    hn hp dense (by omega) (fit.trans_le room) lengths le
  rw [fit]
  have a := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (card_le_card subV))
    (show 0 ≤ fee M n by unfold fee; positivity)
  have b : 9*((∑ i, (rows i).length : ℕ):ℝ) ≤ 10*((∑ i, (pieces i).length : ℕ):ℝ) :=
    by exact_mod_cast pay
  linarith only [a,b,margin]

end OnlineReachabilityPreservers.Terrace
