import OnlineReachabilityPreservers.MarkedComponentExactQuarterOutput
import OnlineReachabilityPreservers.FrozenSmallBudgets
import OnlineReachabilityPreservers.DiagonalBands
import OnlineReachabilityPreservers.FullDisjointUnion
import OnlineReachabilityPreservers.AllSizeLiteralFeasibility

/-! Filling unused path slots without changing the comparisons of the retained rows. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p N P k : ℕ} {half : Bool}

/-- Consecutive numbering preserves the order within both summands. -/
theorem finSumListRows_half {n₁ n₂ p₁ p₂ cutoff : ℕ}
    (left : Fin p₁ → List (Fin n₁)) (right : Fin p₂ → List (Fin n₂))
    (simpleL : ∀ i, (left i).Nodup) (simpleR : ∀ i, (right i).Nodup)
    (freeL : HalfBridgeFree (Before left) cutoff) (freeR : HalfBridgeFree (Before right) cutoff) :
    HalfBridgeFree (Before (finSumListRows left right)) cutoff := by
  let label := finSumFinEquiv (m := p₁) (n := p₂)
  let vertex := finSumFinEquiv (m := n₁) (n := n₂)
  let rows := finSumListRows left right
  have undo (i : Fin (p₁+p₂)) : (rows i).map vertex.symm = sumListRows left right (label.symm i) := by
    simp [rows,finSumListRows,label,vertex,List.map_map]
  have allSimple (i : Fin p₁ ⊕ Fin p₂) : (sumListRows left right i).Nodup := by
    cases i with
    | inl i => exact (simpleL i).map Sum.inl_injective
    | inr i => exact (simpleR i).map Sum.inr_injective
  intro d size bridge earlier
  change Bridge (Before rows) d at bridge
  let moved : Bridge (Before (fun i => sumListRows left right (label.symm i))) d :=
    bridge.mapVertices vertex.symm vertex.symm.injective (fun i _ _ step => by
      simpa only [SourceAudit.BeforeIn,undo] using listBefore_map vertex.symm
        ((undo i).symm ▸ allSimple (label.symm i)) step)
  let lifted : Bridge (Before (sumListRows left right)) d := moved.mapPaths label.symm label.symm.injective (fun _ _ _ step => step)
  have project : label (lifted.arc (Fin.last d)) < label lifted.river := by
    change label (label.symm (bridge.arc (Fin.last d))) < label (label.symm bridge.river)
    simpa using earlier
  cases river : lifted.river with
  | inl i =>
    obtain ⟨localB,hr,ha,_⟩ := sumListRows_project_bridge_left simpleL lifted river
    apply freeL size localB
    rw [← hr,← ha] at project
    simp only [label,finSumFinEquiv_apply_left] at project
    exact project
  | inr i =>
    obtain ⟨localB,hr,ha,_⟩ := sumListRows_project_bridge_right simpleL simpleR lifted river
    apply freeR size localB
    rw [← hr,← ha] at project
    simpa [label] using project

/-- A disjoint literal family can fill any remaining row count allowed
by all-size feasibility on the unused vertices. -/
theorem literal_completion (rows : Fin p → List (Fin n)) (inj : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (allowed : localOrderAdmissible half k rows)
    (v : n ≤ N) (r : p ≤ P)
    (room : P-p ≤ (N-n)+max (2*((N-n)-1)) ((N-n)^2/4)) :
    ∃ out : Fin P → List (Fin N), Function.Injective out ∧
      (∀ i, out i ≠ [] ∧ (out i).Nodup) ∧ localOrderAdmissible half k out ∧
      (∑ i, (rows i).length) + (P-p) ≤ ∑ i, (out i).length := by
  obtain ⟨extra,dist,well,all⟩ := literal_full_all_feasible_iff.mpr room
  obtain ⟨unique,good,_,mass⟩ := finSumListRows_full (cutoff := 0) rows extra inj dist valid well
    (fun _ h => by omega) (fun j _ => all j)
  have legal : localOrderAdmissible half k (finSumListRows rows extra) := by
    have full : BridgeFree (Before extra) k := fun j _ => all j
    cases half
    · exact finSumListRows_full_of_simple rows extra (fun i => (valid i).2) (fun i => (well i).2) allowed full
    · exact finSumListRows_half rows extra (fun i => (valid i).2) (fun i => (well i).2) allowed full.halfFree
  generalize hn : N-n = a at *
  generalize hp : P-p = b at *
  have vn : N = n+a := by omega
  have rp : P = p+b := by omega
  rw [vn,rp]
  refine ⟨_,unique,good,legal,?_⟩
  rw [mass]
  exact Nat.add_le_add_left (show b ≤ ∑ i, (extra i).length from calc
    _ = ∑ _i : Fin b, 1 := by simp
    _ ≤ _ := sum_le_sum fun i _ => List.length_pos_of_ne_nil (well i).1) _

/-- Set aside s vertices for replenishing the path budget. For any
indexed input the literal competitor loses at most an s/n fraction. -/
theorem literal_mass_of_reserve {s : ℕ} (two : 2 ≤ k)
    (room : p ≤ s + max (2*(s-1)) (s^2/4))
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (legal : localOrderAdmissible half k paths) (fit : s ≤ n) :
    ∃ out : Fin p → List (Fin n), Function.Injective out ∧
      (∀ i, out i ≠ [] ∧ (out i).Nodup) ∧ localOrderAdmissible half k out ∧
      (n-s)*(∑ i, (paths i).length) ≤ n*(∑ i, (out i).length) := by
  let marks (i : Fin p) := (paths i).toFinset
  have countVertices : (n-s)*(univ : Finset (Fin n)).card ≤ n*(n-s) := by
    simp [Nat.mul_comm]
  obtain ⟨A, _, vFit, vMass⟩ := trim_weights_ratio (univ : Finset (Fin n))
    (fun v => (occurrences marks v).card) (Nat.sub_le n s) countVertices
  have degreeMass : (∑ v, (occurrences marks v).card) = ∑ i, (paths i).length := by
    rw [sum_occurrences]
    exact sum_congr rfl (fun i _ => List.toFinset_card_of_nodup (simple i))
  have massOnA : (∑ i, (marks i ∩ A).card) = ∑ v ∈ A, (occurrences marks v).card := by
    rw [← rectanglePaths_univ_rows_mass]
    let u := (univ : Finset (Fin p))
    have equal :
        (∑ i : u, (rectanglePaths marks A u i).card) = ∑ i ∈ u, (marks i ∩ A).card := by
      rw [Finset.sum_subtype u (fun _ => Iff.rfl)]
      exact sum_congr rfl fun i _ => by
        have cardEq := restrictListPath_length (simple i.val) A
        rw [← List.toFinset_card_of_nodup (restrictListPath_nodup (simple i.val) A)] at cardEq
        change (restrictListPaths paths A u i).toFinset.card = _ at cardEq
        rwa [restrictListPaths_toFinset] at cardEq
    simpa only [u] using equal.symm
  rw [degreeMass, ← massOnA] at vMass
  let B := univ.filter fun i => 2 ≤ (marks i ∩ A).card
  let part := restrictListPaths paths A B
  have ss (i : B) : (part i).Nodup := restrictListPath_nodup (simple i.val) A
  have ok : localOrderAdmissible half k part := by
    cases half
    · exact restrictListPaths_fullFree simple legal A B
    · exact restrictListPaths_halfFree simple legal A B
  have long (i : B) : 2 ≤ (part i).length := by
    rw [show (part i).length = (marks i.val ∩ A).card from restrictListPath_length (simple i.val) A]
    exact (mem_filter.mp i.property).2
  have mass : (∑ i : B, (part i).length) = ∑ i ∈ B, (marks i ∩ A).card := by
    simp only [part,restrictListPaths, restrictListPath_length (simple _)]
    exact (Finset.sum_subtype B (fun _ => Iff.rfl) (fun i => (marks i ∩ A).card)).symm
  obtain ⟨simple',legal',total,_,length⟩ := relabelListPathsFin_spec part ss ok
  have big (i) : 2 ≤ (relabelListPathsFin part i).length := (length i).symm ▸ long _
  have hf : HalfBridgeFree (Before (relabelListPathsFin part)) k := by
    cases half
    · exact BridgeFree.halfFree legal'
    · exact legal'
  have sub : s ≤ n-Fintype.card A := by rw [Fintype.card_coe]; omega
  have cap : p-Fintype.card B ≤ (n-Fintype.card A)+max (2*((n-Fintype.card A)-1)) ((n-Fintype.card A)^2/4) :=
    (Nat.sub_le _ _).trans (room.trans (Nat.add_le_add sub (max_le_max
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right sub _))
      (Nat.div_le_div_right (Nat.pow_le_pow_left sub 2)))))
  obtain ⟨out,inj,good,valid,keep⟩ := literal_completion (relabelListPathsFin part)
    (nontrivial_halfFree_paths_injective simple' big two hf)
    (fun i => ⟨List.ne_nil_of_length_pos (by have := big i; omega),simple' i⟩)
    legal' (by rw [Fintype.card_coe]; omega : Fintype.card A ≤ n)
    (by simpa using card_le_univ B : Fintype.card B ≤ p) cap
  rw [total,mass,Fintype.card_coe] at keep
  refine ⟨out,inj,good,valid,vMass.trans (Nat.mul_le_mul_left _ (le_trans ?_ keep))⟩
  rw [← sum_add_sum_compl B]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i ∈ Bᶜ, 1 := by
      apply sum_le_sum
      intro i h
      have : ¬2 ≤ (marks i ∩ A).card := fun big => mem_compl.mp h (mem_filter.mpr ⟨mem_univ _,big⟩)
      omega
    _ = _ := by simp [card_compl]

/-- At every feasible exact budget the indexed maximum is within
a factor five of the literal one, with the same mode and cutoff. -/
theorem literal_mass_five (two : 2 ≤ k) (hn : 0 < n)
    (feasible : ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ localOrderAdmissible half k rows)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (legal : localOrderAdmissible half k paths) :
    ∃ out : Fin p → List (Fin n), Function.Injective out ∧
      (∀ i, out i ≠ [] ∧ (out i).Nodup) ∧ localOrderAdmissible half k out ∧
      (∑ i, (paths i).length) ≤ 5*(∑ i, (out i).length) := by
  let s := 3*n/4
  have fit : s ≤ n := by unfold s; omega
  by_cases room : p ≤ s + max (2*(s-1)) (s^2/4)
  · obtain ⟨out,inj,valid,ok,mass⟩ := literal_mass_of_reserve two room paths simple legal fit
    refine ⟨out,inj,valid,ok,?_⟩
    apply Nat.le_of_mul_le_mul_left _ hn
    calc
      _ ≤ 4*(n-s)*(∑ i, (paths i).length) := Nat.mul_le_mul_right _ (by unfold s; omega)
      _ ≤ 4*(n*(∑ i, (out i).length)) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ mass
      _ ≤ _ := by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨out,inj,valid,ok⟩ := feasible
  have floor : p ≤ ∑ i, (out i).length := calc
    _ = ∑ _i : Fin p, 1 := by simp
    _ ≤ _ := sum_le_sum fun i _ => List.length_pos_of_ne_nil (valid i).1
  refine ⟨out,inj,valid,ok,le_trans ?_ (Nat.mul_le_mul_left 5 floor)⟩
  have hf : HalfBridgeFree (Before paths) k := by
    cases half
    · exact BridgeFree.halfFree legal
    · exact legal
  have cap := listMass_square_le_halfTwo paths simple hf two
  have area : n*n ≤ 8*p := by
    have h : (3*n)^2 ≤ (4*(s+1))^2 := Nat.pow_le_pow_left (by unfold s; omega) _
    have a : (s+1)^2 ≤ 4*p := by
      rw [show (s+1)^2 = s^2+2*s+1 by ring]; omega
    rw [mul_pow,mul_pow,pow_two n] at h
    omega
  let M := ∑ i, (paths i).length
  change M^2 ≤ p*(2*(n*n-n)+M) at cap
  change M ≤ 5*p
  by_contra! large
  have eq : M^2 > 5*p*M := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right large (by omega)
  have le : 2*(n*n-n)+M ≤ 5*M := by omega
  exact eq.not_ge (cap.trans (by rw [mul_assoc 5,mul_left_comm 5]; exact Nat.mul_le_mul_left _ le))


/-- Every counted triangle at n ≥ 12 gives a full square at twice
the scale, including budgets with more paths than vertices. -/
theorem diagonal_band_to_square (hn : 12 ≤ n) (band : DiagonalCleaningBand half k n) :
    ∃ v ≤ n, ∃ q ≤ n, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      localOrderAdmissible half k clean ∧ listOutputAverageCaps clean ∧
      ∀ N P : ℕ, 2*n ≤ N → N ≤ 4*n → n ≤ P → P ≤ 4*n →
        (∃ rows : Fin P → List (Fin N), Function.Injective rows ∧
          (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ localOrderAdmissible half k rows ∧
          (∑ i, (clean i).length) ≤ ∑ i, (rows i).length) ∧
        (∀ other : Fin P → List (Fin N), (∀ i, (other i).Nodup) →
          localOrderAdmissible half k other →
          (∑ i, (other i).length) ≤ (16*(4*(18*(25600*(4*(2*2^24)^2)))))*
            (∑ i, (clean i).length)) := by
  obtain ⟨v,hv,q,hq,clean,dist,valid,legal,caps,all⟩ := band
  obtain ⟨⟨base,inj,well,ok,large⟩,bound⟩ := all n n le_rfl le_rfl (by omega)
  refine ⟨v,hv,q,hq,clean,dist,valid,legal,caps,?_⟩
  intro N P lo hi rp top
  have room : P-n ≤ N-n + max (2*(N-n-1)) ((N-n)^2/4) := by
    have area : 12*n ≤ (N-n)^2 := by
      rw [sq]
      exact Nat.mul_le_mul (by omega) (by omega)
    omega
  obtain ⟨out,d,s,a,m⟩ := literal_completion base inj well ok (by omega : n ≤ N) rp room
  refine ⟨⟨out,d,s,a,large.trans ((Nat.le_add_right _ _).trans m)⟩,?_⟩
  intro other ss allowed
  rw [mul_assoc 16]
  exact scaled_rectangle_mass_bound (by decide : 0 < 4) (by decide : 0 < 4) bound hi top other ss allowed

end OnlineReachabilityPreservers
