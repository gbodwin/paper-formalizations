import OnlineReachabilityPreservers.HalfFiveSequentialFitting
import OnlineReachabilityPreservers.HalfAllLiteralCapacity
/-! Half-five cleaning with both budgets and all four original-average caps. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

/-- Count both ends of every opposite pair. Each pair has at least
two common labels, so its endpoint count is at most four times its potential. -/
theorem partneredLabels_le_four_potential {n p : ℕ} (rows : Fin p → List (Fin n)) :
    (∑ i, (partneredLabels rows i).card) ≤ 4 * oppositePairOverlapPotential rows := by
  classical
  let common (a : Fin p × Fin p) := (rows a.1).toFinset ∩ (rows a.2).toFinset
  let ends (a : Fin p × Fin p) := ({a.1,a.2} : Finset (Fin p)) ×ˢ (common a)
  let support (i : Fin p) := ({i} : Finset (Fin p)) ×ˢ (partneredLabels rows i)
  have disj : (↑(univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint support := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun c a b =>
      ne ((mem_singleton.mp (mem_product.mp a).1).symm.trans (mem_singleton.mp (mem_product.mp b).1))
  have subset : univ.biUnion support ⊆ (orderedOppositePairs rows).biUnion ends := by
    intro c on
    obtain ⟨i,_,inc⟩ := mem_biUnion.mp on
    obtain ⟨first,label⟩ := mem_product.mp inc
    obtain ⟨_,j,rev⟩ := mem_filter.mp label
    have eq := mem_singleton.mp first
    have hi := List.mem_toFinset.mpr rev.mem_both.1
    have hj := List.mem_toFinset.mpr rev.mem_both.2
    rcases lt_or_gt_of_ne rev.ne_rows with lt | gt
    · exact mem_biUnion.mpr ⟨(i,j),mem_orderedOppositePairs.mpr ⟨c.2,lt,rev⟩,
        mem_product.mpr ⟨mem_insert.mpr (.inl eq),mem_inter.mpr ⟨hi,hj⟩⟩⟩
    · exact mem_biUnion.mpr ⟨(j,i),mem_orderedOppositePairs.mpr ⟨c.2,gt,rev.symm⟩,
        mem_product.mpr ⟨mem_insert.mpr (.inr (mem_singleton.mpr eq)),mem_inter.mpr ⟨hj,hi⟩⟩⟩
  have count := (card_le_card subset).trans card_biUnion_le
  rw [card_biUnion disj] at count
  simp only [support,card_product,card_singleton,one_mul] at count
  refine count.trans ?_
  change (∑ a ∈ orderedOppositePairs rows, (ends a).card) ≤
    4 * ∑ a ∈ orderedOppositePairs rows, ((common a).card - 1)
  rw [mul_sum]
  apply sum_le_sum
  intro a ha
  obtain ⟨x,lt,rev⟩ := mem_orderedOppositePairs.mp ha
  have hx : x ∈ common a := mem_inter.mpr
    ⟨List.mem_toFinset.mpr rev.mem_both.1,List.mem_toFinset.mpr rev.mem_both.2⟩
  obtain ⟨y,h⟩ := rev
  have hy : y ∈ common a ∧ x ≠ y := by
    rcases h with ⟨f,b⟩ | ⟨f,b⟩
    · exact ⟨mem_inter.mpr ⟨List.mem_toFinset.mpr f.2.1,List.mem_toFinset.mpr b.1⟩,listBefore_ne f⟩
    · exact ⟨mem_inter.mpr ⟨List.mem_toFinset.mpr b.1,List.mem_toFinset.mpr f.2.1⟩,listBefore_ne b |>.symm⟩
  have wide : 1 < (common a).card := one_lt_card.mpr ⟨x,hx,y,hy.1,hy.2⟩
  unfold ends
  rw [card_product,card_pair lt.ne]
  omega

private theorem weighted_trim_margin {K M W R a : ℕ} (pos : 0 < M)
    (lo : 14*M ≤ 26*K) (hi : 61*K ≤ 34*M)
    (cap : 13*W + 56*M ≤ 117*K) (split : R+a = K)
    (loss : 15*M*a ≤ W^2) : 14*M ≤ 27*R := by
  have lower : 14*(M : ℝ) ≤ 26*K := by exact_mod_cast lo
  have upper : 61*(K : ℝ) ≤ 34*M := by exact_mod_cast hi
  have charge : 13*(W : ℝ) + 56*M ≤ 117*K := by exact_mod_cast cap
  have paid : 15*(M : ℝ)*a ≤ (W : ℝ)^2 := by exact_mod_cast loss
  have sum : (R : ℝ)+a = K := by exact_mod_cast split
  have interval := mul_nonneg (sub_nonneg.mpr lower) (sub_nonneg.mpr upper)
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) W)
    (show (W : ℝ) ≤ 9*K - 56/13*M by linarith) 2
  have m : 0 < (M : ℝ) := by exact_mod_cast pos
  have enough : (M : ℝ) * (14*M) ≤ M * (27*R) := by
    nlinarith only [interval,sq,paid,congrArg (fun x : ℝ => (M:ℝ)*x) sum,
      mul_nonneg m.le (sub_nonneg.mpr upper),mul_nonneg m.le (sub_nonneg.mpr lower),sq_nonneg (M:ℝ)]
  exact_mod_cast le_of_mul_le_mul_left enough m

/-- Half-five regularization at the original averages for indexed rows. -/
theorem regularization_list_frozen_half_five {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  classical
  let M := ∑ i, (rows i).length
  by_cases low : M ≤ 8*max n p
  · obtain ⟨v,vFit,q,qFit,clean,nodup,allowed,lower,upper,caps⟩ :=
      regularization_list_frozen_low_mass rows simple free (by decide) hn hp dense long low
    exact ⟨v,vFit,q,qFit,clean,nodup,fun _ ok bridge _ => (allowed ok).false bridge,by omega,upper,caps⟩
  have nRoom : 8*n ≤ M := (Nat.mul_le_mul_left _ (le_max_left n p)).trans (le_of_lt (not_le.mp low))
  have pRoom : 8*p ≤ M := (Nat.mul_le_mul_left _ (le_max_right n p)).trans (le_of_lt (not_le.mp low))
  obtain ⟨kept,sub,unique,credit⟩ := exists_partner_repair_of_interior_reversals rows simple
    (fun _ h => free (h.trans (by decide)))
  have nodup i := (sub i).nodup (simple i)
  have allowed : HalfBridgeFree (Before kept) 5 :=
    localOrderAdmissible_of_sublist (half := true) simple sub free
  let K := ∑ i, (kept i).length
  have upper : K ≤ M := sum_le_sum fun i _ => (sub i).length_le
  by_cases enough : 34*M ≤ 61*K
  · exact regularization_list_frozen_half_five_of_sequential_packed_fitting kept nodup allowed unique
      hn hp nRoom long enough upper
  let L := 4*M/p
  have positive : 0 < L := (four_average_width hp long).1
  obtain ⟨sizes,pieces,ps,pf,pu,width,mass,load,dominates,total,rest⟩ :=
    split_of_weighted_opposite_partners kept nodup allowed unique positive
  let J := Σₗ i : Fin p, Fin (sizes i)
  let full : Finset J := univ.filter fun i => L ≤ load i
  have few : (univ \ full).card ≤ p := by
    have eq : univ \ full = univ.filter fun i => load i < L := by ext; simp [full]
    rwa [eq]
  have cap : 15*M ≤ 4*(L*p) := by
    have round := four_average_width_product hp (M := M)
    change 4*M < L*p+p at round
    omega
  have heavy := partneredLabels_le_four_potential kept
  have charge : 13*(∑ i, load i) + 56*M ≤ 117*K := by omega
  have fit : ∑ i, load i ≤ L*p := by omega
  obtain ⟨chosen,fits,paid⟩ := trim_full_weight_blocks_quadratic_of_lower_bound load full positive
    (fun i hi => (mem_filter.mp hi).2) few fit
  let selected (i : chosen) := pieces i.val
  have selectedFree : HalfBridgeFree (Before selected) 5 := by
    intro k limit b earlier
    exact pf limit (b.mapPaths Subtype.val Subtype.val_injective (fun _ _ _ h => h)) earlier
  have selectedUnique : UniqueOppositePartnersAtVertices selected := by
    intro x i j k first second
    exact Subtype.ext (pu first second)
  let loss := ∑ i ∈ univ \ chosen, (pieces i).length
  have split : (∑ i, (selected i).length) + loss = K := by
    change (∑ i : chosen, (pieces i.val).length) + loss = _
    rw [← Finset.sum_subtype chosen (fun _ => Iff.rfl) (fun i => (pieces i).length)]
    exact (add_comm _ _).trans ((sum_sdiff (subset_univ chosen)).trans mass)
  have realLoss : 15*M*loss ≤ (∑ i, load i)^2 :=
    (Nat.mul_le_mul cap (sum_le_sum fun i _ => dominates i)).trans paid
  have retained := weighted_trim_margin (show 0 < M by omega) (by omega) (by omega) charge split realLoss
  exact regularization_list_frozen_half_five_of_packed_vertices_and_fitted_rows selected
    (fun i => ps i.val) selectedFree selectedUnique hn hp nRoom long
    (fun i => width i.val) (by simpa only [Fintype.card_coe] using fits) retained (by omega)

/-- Half-five regularization at the original averages for distinct nonempty rows. -/
theorem regularization_literal_frozen_half_five {n p : ℕ}
      (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
      (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
      (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 2000*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,retain,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 2000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five rows
        (fun i => (valid i).2) free hn hp dense long)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,retain,upper,caps⟩

/-- At half cutoff five, a constant fraction of the unrestricted maximum
fits both budgets and all four original-average caps. -/
theorem localOrderExtremal_frozen_half_five (n p : ℕ) (hn : 0 < n) (hp : 0 < p) :
    ∃ paths : Fin p → List (Fin n), (∀ i, (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 5 ∧
      (∀ other : Fin p → List (Fin n), (∀ i, (other i).Nodup) → HalfBridgeFree (Before other) 5 →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
        (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
        M ≤ 2000*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨paths,simple,free,maximal,dense,long⟩ := localOrderExtremal_isDense n p 5 true hn hp
  exact ⟨paths,simple,free,maximal,regularization_list_frozen_half_five paths simple free hn hp dense long⟩

/-- The half-five cleaning bound relative to the literal exact-count
maximum, whenever the original budgets admit an eligible family. -/
theorem localOrderDistinctExtremal_frozen_half_five {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (capacity : p ≤ n + n.choose 2 + (if 2 ≤ n then 1 else 0)) :
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 5 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 5 →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
        Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
        (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
        M ≤ 2000*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  have feasible := (literal_half_feasible_iff_of_four_le (k := 5) (by decide)).mpr capacity
  obtain ⟨paths,distinct,rows,free,maximal,dense,_⟩ :=
    localOrderDistinctExtremal_isDense (k := 5) true hp feasible
  obtain ⟨v,vc,q,qc,clean,inj,valid,allowed,lower,upper,caps⟩ :=
    regularization_literal_frozen_half_five paths distinct rows free hn hp dense
  exact ⟨paths,distinct,rows,free,maximal,v,vc,q,qc,clean,inj,fun i => (valid i).1,
    fun i => (valid i).2,allowed,lower,upper,caps⟩

end OnlineReachabilityPreservers
