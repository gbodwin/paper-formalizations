import OnlineReachabilityPreservers.CompatibleOutputPathCopies
import OnlineReachabilityPreservers.DistinctPathBudgets
import OnlineReachabilityPreservers.FrozenCappedRectangle
import OnlineReachabilityPreservers.FrozenDegreeClipping
import OnlineReachabilityPreservers.FrozenRoundedWidthTrimming

/-! Constant retention from a positive integer peeling margin in a capped rectangle. -/

namespace OnlineReachabilityPreservers

open Finset

/-- A capped rectangle whose mass strictly exceeds its rounded peeling charge
supplies a positive frozen block. Repeat that block to retain at least
one eighth of the target mass, retaining both budgets and the cutoff. -/
theorem regularization_list_frozen_of_positive_rounded_capped_rectangle {I V : Type*}
    [LinearOrder I] [Fintype I] [LinearOrder V] [Fintype V] {n p M cutoff : ℕ} {half : Bool}
    (pieces : I → List V) (simple : ∀ i, (pieces i).Nodup) (allowed : localOrderAdmissible half cutoff pieces)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (length : ∀ i, (pieces i).length ≤ 4*M/p)
    (degree : ∀ v, (occurrences (fun i => (pieces i).toFinset) v).card ≤ 4*M/n)
    (upper : (∑ i, (pieces i).length) ≤ M)
    (A : Finset V) (B : Finset I) (va : A.card ≤ n) (pa : B.card ≤ p)
    (margin : ((M-1)/(4*n))*A.card + ((M-1)/(4*p))*B.card <
      ∑ i ∈ B, ((pieces i).toFinset ∩ A).card) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half cutoff clean ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let charge := ((M-1)/(4*n))*A.card + ((M-1)/(4*p))*B.card
  let raw := ∑ i ∈ B, ((pieces i).toFinset ∩ A).card
  have covers : M+M*charge≤M*raw := calc
    _ = M*(charge+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left M (Nat.succ_le_of_lt margin)
  obtain ⟨v,vFits,q,qFits,block,blockSimple,blockAllowed,kept,blockUpper,blockCaps⟩ :=
    regularization_list_frozen_of_rounded_peel_rectangle pieces simple allowed hn hp dense long
      length degree upper A B va pa covers
  have massPos : 0 < ∑ i, (block i).length := by
    by_contra! zero
    rw [Nat.eq_zero_of_le_zero zero,Nat.mul_zero] at kept
    exact (hn.trans_le dense).not_ge kept
  have active : ∃ i, 0 < (block i).length := by
    by_contra! zero
    have all : (∑ i, (block i).length) = 0 := sum_eq_zero (fun i _ => Nat.eq_zero_of_le_zero (zero i))
    exact massPos.ne' all
  obtain ⟨i,nonempty⟩ := active
  have qPos : 0 < q := Nat.zero_lt_of_lt i.isLt
  obtain ⟨x,_⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp nonempty)
  have vPos : 0 < v := Nat.zero_lt_of_lt x.isLt
  obtain ⟨v',v'Fit,q',q'Fit,clean,cleanSimple,cleanAllowed,enough,cleanUpper,cleanCaps,_,_⟩ :=
    exists_frozen_caps_from_fitting_path_block block blockSimple blockAllowed blockCaps vPos qPos
      vFits qFits massPos blockUpper
  exact ⟨v',v'Fit,q',q'Fit,clean,cleanSimple,cleanAllowed,enough,cleanUpper,cleanCaps⟩

private theorem rounded_margin_of_real {M n p a b raw : ℕ} (hn : 0<n) (hp : 0<p)
    (margin : (M:ℝ)/(4*(n:ℝ))*a + (M:ℝ)/(4*(p:ℝ))*b < raw) :
    ((M-1)/(4*n))*a+((M-1)/(4*p))*b<raw := by
  have lower {q : ℕ} (positive : 0<q) : (((M-1)/(4*q):ℕ):ℝ)≤(M:ℝ)/(4*(q:ℝ)) := by
    apply (le_div_iff₀ (by positivity : (0:ℝ)<4*(q:ℝ))).mpr
    exact_mod_cast (Nat.div_mul_le_self (M-1) (4*q)).trans (Nat.sub_le M 1)
  have first := mul_le_mul_of_nonneg_right (lower hn) (Nat.cast_nonneg (α := ℝ) a)
  have second := mul_le_mul_of_nonneg_right (lower hp) (Nat.cast_nonneg (α := ℝ) b)
  exact_mod_cast (add_le_add first second).trans_lt margin

/-- A capped rectangle whose mass strictly exceeds its peeling charge
supplies a positive frozen block. Repeat that block to retain at least
one eighth of the target mass, retaining both budgets and the cutoff. -/
theorem regularization_list_frozen_of_positive_capped_rectangle {I V : Type*}
    [LinearOrder I] [Fintype I] [LinearOrder V] [Fintype V] {n p M cutoff : ℕ} {half : Bool}
    (pieces : I → List V) (simple : ∀ i, (pieces i).Nodup) (allowed : localOrderAdmissible half cutoff pieces)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (length : ∀ i, (pieces i).length ≤ 4*M/p)
    (degree : ∀ v, (occurrences (fun i => (pieces i).toFinset) v).card ≤ 4*M/n)
    (upper : (∑ i, (pieces i).length) ≤ M)
    (A : Finset V) (B : Finset I) (va : A.card ≤ n) (pa : B.card ≤ p)
    (margin : (M:ℝ)/(4*(n:ℝ))*A.card + (M:ℝ)/(4*(p:ℝ))*B.card <
      ((∑ i ∈ B, ((pieces i).toFinset ∩ A).card : ℕ):ℝ)) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half cutoff clean ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  exact regularization_list_frozen_of_positive_rounded_capped_rectangle pieces simple allowed hn hp dense long
    length degree upper A B va pa (rounded_margin_of_real hn hp margin)

/-- A starting mean path length above four forces every witness row to
be nontrivial. The preserved half-two exclusion makes the rows distinct. -/
theorem regularization_list_frozen_distinct_of_positive_rounded_capped_rectangle {I V : Type*}
    [LinearOrder I] [Fintype I] [LinearOrder V] [Fintype V] {n p M cutoff : ℕ} {half : Bool}
    (pieces : I → List V) (simple : ∀ i, (pieces i).Nodup) (allowed : localOrderAdmissible half cutoff pieces)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (strict : 4*p < M) (two : 2 ≤ cutoff)
    (length : ∀ i, (pieces i).length ≤ 4*M/p)
    (degree : ∀ v, (occurrences (fun i => (pieces i).toFinset) v).card ≤ 4*M/n)
    (upper : (∑ i, (pieces i).length) ≤ M)
    (A : Finset V) (B : Finset I) (va : A.card ≤ n) (pa : B.card ≤ p)
    (margin : ((M-1)/(4*n))*A.card + ((M-1)/(4*p))*B.card <
      ∑ i ∈ B, ((pieces i).toFinset ∩ A).card) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half cutoff clean ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFits,q,qFits,clean,cleanSimple,cleanAllowed,retained,cleanUpper,caps⟩ :=
    regularization_list_frozen_of_positive_rounded_capped_rectangle pieces simple allowed hn hp dense (by omega)
      length degree upper A B va pa margin
  have one : (1:ℝ) < (M:ℝ)/(4*(p:ℝ)) := by
    apply (lt_div_iff₀ (mul_pos (by norm_num) (Nat.cast_pos.mpr hp))).mpr
    rw [one_mul]
    exact_mod_cast strict
  have longRows (i : Fin q) : 2 ≤ (clean i).length := by
    have ltLen : (1:ℝ) < (clean i).length := one.trans_le (caps.2 i).1
    have natural : 1 < (clean i).length := by exact_mod_cast ltLen
    exact Nat.succ_le_of_lt natural
  have halfFree : HalfBridgeFree (SourceAudit.BeforeIn clean) cutoff := by
    cases half
    · exact (show BridgeFree (SourceAudit.BeforeIn clean) cutoff from cleanAllowed).halfFree
    · exact cleanAllowed
  have distinct : Function.Injective clean := nontrivial_halfFree_paths_injective cleanSimple longRows two halfFree
  have nonempty (i : Fin q) : clean i ≠ [] := List.length_pos_iff.mp (zero_lt_two.trans_le (longRows i))
  exact ⟨v,vFits,q,qFits,clean,distinct,nonempty,cleanSimple,cleanAllowed,retained,cleanUpper,caps⟩

/-- A starting mean path length above four forces every witness row to
be nontrivial. The preserved half-two exclusion makes the rows distinct. -/
theorem regularization_list_frozen_distinct_of_positive_capped_rectangle {I V : Type*}
    [LinearOrder I] [Fintype I] [LinearOrder V] [Fintype V] {n p M cutoff : ℕ} {half : Bool}
    (pieces : I → List V) (simple : ∀ i, (pieces i).Nodup) (allowed : localOrderAdmissible half cutoff pieces)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (strict : 4*p < M) (two : 2 ≤ cutoff)
    (length : ∀ i, (pieces i).length ≤ 4*M/p)
    (degree : ∀ v, (occurrences (fun i => (pieces i).toFinset) v).card ≤ 4*M/n)
    (upper : (∑ i, (pieces i).length) ≤ M)
    (A : Finset V) (B : Finset I) (va : A.card ≤ n) (pa : B.card ≤ p)
    (margin : (M:ℝ)/(4*(n:ℝ))*A.card + (M:ℝ)/(4*(p:ℝ))*B.card <
      ((∑ i ∈ B, ((pieces i).toFinset ∩ A).card : ℕ):ℝ)) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half cutoff clean ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  exact regularization_list_frozen_distinct_of_positive_rounded_capped_rectangle pieces simple allowed hn hp dense strict two
    length degree upper A B va pa (rounded_margin_of_real hn hp margin)

/-- Capping lengths and then degrees by deletion suffices when the exact
clipping loss and the rounded peeling charge together are below the
input mass. The degree loss uses the length-capped family. -/
theorem regularization_list_frozen_after_length_degree_clipping_of_positive_margin {half : Bool} {k n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (loss : let M := ∑ i, (paths i).length
      let L := 4*M/p
      let D := 4*M/n
      listLengthExcess paths L + listDegreeExcess (fun i => (paths i).take L) D +
        (((M-1)/(4*n))*n + ((M-1)/(4*p))*p) < M) :
    let M := ∑ i, (paths i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let D := 4*M/n
  let L := 4*M/p
  let short (i : Fin p) := (paths i).take L
  let kept := clipListDegrees short D
  have subShort (i : Fin p) : (short i).Sublist (paths i) := List.take_sublist _ _
  have sub (i : Fin p) : (kept i).Sublist (paths i) := (clipListDegrees_sublist short D i).trans (subShort i)
  have simpleKept (i : Fin p) : (kept i).Nodup := (sub i).nodup (simple i)
  have legal := localOrderAdmissible_of_sublist simple sub allowed
  have pathCap (i : Fin p) : (kept i).length ≤ L :=
    (clipListDegrees_sublist short D i).length_le.trans (by simp [short])
  obtain ⟨degreeCap,degreeLoss⟩ := clipListDegrees_counts short D (fun i => (subShort i).nodup (simple i))
  have pathLoss : (∑ i, (short i).length)+listLengthExcess paths L = M := by
    unfold M listLengthExcess
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [show (short i).length = min L (paths i).length from List.length_take]
    omega
  change (∑ i, (kept i).length)+listDegreeExcess short D = ∑ i, (short i).length at degreeLoss
  change listLengthExcess paths L + listDegreeExcess short D +
    (((M-1)/(4*n))*n + ((M-1)/(4*p))*p) < M at loss
  have margin : ((M-1)/(4*n))*n + ((M-1)/(4*p))*p < ∑ i, (kept i).length := by omega
  have upper : (∑ i, (kept i).length) ≤ M := sum_le_sum fun i _ => (sub i).length_le
  have degreeFits (v : Fin n) : (occurrences (fun i => (kept i).toFinset) v).card≤D :=
    (degreeCap v).trans_le (min_le_left _ _)
  refine regularization_list_frozen_of_positive_rounded_capped_rectangle kept simpleKept legal hn hp dense long
    pathCap degreeFits upper (univ : Finset (Fin n)) (univ : Finset (Fin p)) (by simp) (by simp) ?_
  simpa only [card_univ,Fintype.card_fin,inter_univ,List.toFinset_card_of_nodup (simpleKept _)] using margin

local notation "Before" => SourceAudit.BeforeIn

/-- The half-two row-pair bound limits length loss. The half-three
intersection bound on the shortened rows then limits degree loss.
This accounts for the smaller mass in the second step. -/
theorem regularization_list_frozen_of_half_three_clipping_budget {half : Bool} {k n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (three : 3 ≤ k) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (fits : let M := ∑ i, (paths i).length
      let L := 4*M/p
      let D := 4*M/n
      let G := 4*D-2
      let maxLengthLoss := min M (2*(n*n-n)/(4*L-2))
      let charge := ((M-1)/(4*n))*n + ((M-1)/(4*p))*p
      (G-2)*maxLengthLoss + (p*p-p) + 2*M + G*charge < G*M) :
    let M := ∑ i, (paths i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let L := 4*M/p
  let D := 4*M/n
  let G := 4*D-2
  let charge := ((M-1)/(4*n))*n + ((M-1)/(4*p))*p
  let short (i : Fin p) := (paths i).take L
  let T := listLengthExcess paths L
  let Y := listDegreeExcess short D
  let S := ∑ i, (short i).length
  let pairs := p*p-p
  let maxLengthLoss := min M (2*(n*n-n)/(4*L-2))
  change (G-2)*maxLengthLoss+pairs+2*M+G*charge<G*M at fits
  have lPos : 0<L := (four_average_width hp long).1
  have dPos : 0<D := (four_average_width hn dense).1
  have lFactor : 0<4*L-2 := by omega
  have gTwo : 2≤G := by dsimp [G]; omega
  have free : HalfBridgeFree (Before paths) k := by
    cases half
    · exact (show BridgeFree (Before paths) k from allowed).halfFree
    · exact allowed
  have sub (i : Fin p) : (short i).Sublist (paths i) := List.take_sublist _ _
  have shortSimple (i : Fin p) : (short i).Nodup := (sub i).nodup (simple i)
  have shortFree : HalfBridgeFree (Before short) k :=
    localOrderAdmissible_of_sublist (half := true) simple sub free
  have pathLoss : S+T=M := by
    unfold S T M listLengthExcess
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [show (short i).length = min L (paths i).length from List.length_take]
    omega
  have rowOverflow : (4*L-2)*T ≤ 2*(n*n-n) := listLengthExcess_mul_le_halfTwo paths simple free (by omega) lPos
  have tFits : T≤maxLengthLoss := le_min (by omega)
    ((Nat.le_div_iff_mul_le lFactor).mpr (by rwa [Nat.mul_comm T]))
  have degreeOverflow : G*Y≤pairs+2*S := by
    apply le_trans _ (listDegree_square_sub_sum_le_halfThree short shortSimple shortFree three)
    unfold Y listDegreeExcess
    rw [mul_sum]
    exact sum_le_sum fun _ _ => overflow_le_ordered_pairs dPos
  have split : G*T=(G-2)*T+2*T := by rw [← Nat.add_mul,Nat.sub_add_cancel gTwo]
  have both : G*(T+Y)≤(G-2)*T+pairs+2*M := by
    rw [Nat.mul_add,split]
    omega
  have charged : G*(T+Y+charge) < G*M := calc
    _ ≤ (G-2)*T+pairs+2*M+G*charge := by
      rw [Nat.mul_add]
      exact Nat.add_le_add_right both _
    _ ≤ (G-2)*maxLengthLoss+pairs+2*M+G*charge := by
      gcongr
    _ < _ := fits
  have loss : T+Y+charge<M := by
    by_contra! tooLarge
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left G tooLarge)) charged
  exact regularization_list_frozen_after_length_degree_clipping_of_positive_margin paths simple allowed hn hp dense long loss

/-- Once admissible split pieces have a positive integer surplus after
both width losses and both lower charges, repetition keeps at least `M/8`. -/
theorem regularization_list_frozen_after_positive_exact_width_charge {V I : Type*}
    [LinearOrder V] [Fintype V] [LinearOrder I] [Fintype I] {half : Bool} {k n p M : ℕ}
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k (listRegularizedPaths paths (4*M/n) (4*M/p)))
    (hn : 0<n) (hp : 0<p) (dense : n≤M) (long : p≤M)
    (vertices : Fintype.card V≤n) (rows : Fintype.card I≤p) (upper : ∑ i, (paths i).length≤M)
    (room : let K := ∑ i, (paths i).length
      quadraticWidthTrimCharge n p M K+frozenLowerPeelCharge n p M<K) :
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let D := 4*M/n
  let L := 4*M/p
  let pieces := listRegularizedPaths paths D L
  let K := ∑ i, (paths i).length
  have posD : 0<D := (four_average_width hn dense).1
  have posL : 0<L := (four_average_width hp long).1
  have pieceSimple := listRegularizedPaths_simple paths simple D L
  obtain ⟨mass,length,degree⟩ := regularization_list_mass_caps paths simple D L posD posL
  obtain ⟨A,fitA,B,fitB,trim⟩ :=
    listRegularizedPaths_exists_rectangle_of_quadratic_width_charge paths simple hn hp dense long vertices rows upper
  refine regularization_list_frozen_of_positive_rounded_capped_rectangle pieces pieceSimple allowed hn hp dense long
    length degree (mass.trans_le upper) A B fitA fitB ?_
  have fee : ((M-1)/(4*n))*A.card+((M-1)/(4*p))*B.card≤frozenLowerPeelCharge n p M := by
    simpa only [frozenLowerPeelCharge,Nat.mul_comm n,Nat.mul_comm p] using
      (Nat.add_le_add (Nat.mul_le_mul_left ((M-1)/(4*n)) fitA) (Nat.mul_le_mul_left ((M-1)/(4*p)) fitB))
  change K≤(∑ i ∈ B, ((pieces i).toFinset∩A).card)+quadraticWidthTrimCharge n p M K at trim
  change quadraticWidthTrimCharge n p M K+frozenLowerPeelCharge n p M<K at room
  have margin : ((M-1)/(4*n))*A.card+((M-1)/(4*p))*B.card < (∑ i ∈ B, ((pieces i).toFinset∩A).card) := by
    omega
  exact margin

end OnlineReachabilityPreservers
