import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import OnlineReachabilityPreservers.OutputAverageDistinctCleaning
import OnlineReachabilityPreservers.ShortReturnSharedClipping

/-! Two-coordinate weak uniformization and split-free output-average cleaning.

The projection refinement specializes Theorem 5 of Alon, Newman,
Shen, Tardos and Vereshchagin, *Partitioning multi-dimensional sets
in a small number of “uniform” parts*.
-/

namespace OnlineReachabilityPreservers

open Finset

variable {E A B : Type*} [DecidableEq A] [DecidableEq B]

/-- The number of elements with a specified coordinate. -/
def projectionFiberCard (S : Finset E) (f : E → A) (y : A) : ℕ :=
  (S.filter (fun x => f x = y)).card

/-- Every coordinate fiber is at most c times the mean over occupied coordinates. -/
def ProjectionWeakUniform (S : Finset E) (f : E → A) (c : ℕ) : Prop :=
  ∀ y, (S.image f).card * projectionFiberCard S f y ≤ c*S.card

private theorem projectionFiberCard_mono {S T : Finset E} (sub : T ⊆ S)
    (f : E → A) (y : A) : projectionFiberCard T f y ≤ projectionFiberCard S f y :=
  card_le_card (filter_subset_filter _ sub)

private theorem ProjectionWeakUniform.mono_scale {S : Finset E} {f : E → A} {a b : ℕ}
    (uniform : ProjectionWeakUniform S f a) (scale : a ≤ b) :
    ProjectionWeakUniform S f b :=
  fun y => (uniform y).trans (Nat.mul_le_mul_right _ scale)

private theorem ProjectionWeakUniform.restrict_half {S T : Finset E} {f : E → A} {c : ℕ}
    (uniform : ProjectionWeakUniform S f c) (sub : T ⊆ S) (keep : S.card ≤ 2*T.card) :
    ProjectionWeakUniform T f (2*c) := by
  intro y
  calc
    _ ≤ (S.image f).card * projectionFiberCard S f y :=
      Nat.mul_le_mul (card_le_card (image_mono f sub)) (projectionFiberCard_mono sub f y)
    _ ≤ c*S.card := uniform y
    _ ≤ c*(2*T.card) := Nat.mul_le_mul_left c keep
    _ = (2*c)*T.card := by ring

/-- At one projection, dividing the exponent roughly in half costs
at most half the mass. Other projections can use the subset bound. -/
private theorem projection_weak_uniform_step {S : Finset E} (nonempty : S.Nonempty)
    (f : E → A) (a : ℕ) (uniform : ProjectionWeakUniform S f (2^a)) :
    ∃ T ⊆ S, S.card ≤ 2*T.card ∧ ProjectionWeakUniform T f (2^(a/2+2)) := by
  classical
  let j := a/2
  let N := (S.image f).card
  let K := S.card
  let low := S.filter (fun e => N*projectionFiberCard S f (f e) ≤ 2^j*K)
  let high := S \ low
  have lowSub : low ⊆ S := filter_subset _ _
  have highSub : high ⊆ S := sdiff_subset
  have splitMass : high.card+low.card=K := card_sdiff_add_card_eq_card lowSub
  have lowBound (y : A) : (low.image f).card * projectionFiberCard low f y ≤ 2^j*K := by
    by_cases active : (low.filter (fun e => f e=y)).Nonempty
    · obtain ⟨e,selected⟩ := active
      have atY : f e = y := (mem_filter.mp selected).2
      have bound := (mem_filter.mp (mem_filter.mp selected).1).2
      rw [atY] at bound
      exact (Nat.mul_le_mul (card_le_card (image_mono f lowSub))
        (projectionFiberCard_mono lowSub f y)).trans bound
    · have empty : projectionFiberCard low f y=0 :=
        card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp active)
      simp [empty]
  by_cases heavier : K ≤ 2*low.card
  · refine ⟨low,lowSub,heavier,?_⟩
    have bound := lowBound
    intro y
    calc
      _ ≤ 2^j*K := bound y
      _ ≤ 2^(j+1)*low.card := by
        rw [pow_succ, Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ heavier
      _ ≤ 2^(a/2+2)*low.card :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by dsimp [j]; omega))
  · refine ⟨high,highSub,by omega,?_⟩
    have highHalf : K ≤ 2*high.card := by omega
    have aboveThreshold (y : A) (on : y ∈ high.image f) : 2^j*K ≤ N*projectionFiberCard S f y := by
      obtain ⟨e,member,rfl⟩ := mem_image.mp on
      obtain ⟨onS,notLow⟩ := mem_sdiff.mp member
      exact (Nat.lt_of_not_ge (fun bound => notLow (mem_filter.mpr ⟨onS,bound⟩))).le
    have summed : 2^j * (high.image f).card ≤ N := by
      apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr nonempty : 0<K)
      calc
        (2^j*(high.image f).card)*K = ∑ _y ∈ high.image f, 2^j*K := by
          simp only [sum_const,nsmul_eq_mul]
          ac_rfl
        _ ≤ ∑ y ∈ high.image f, N*projectionFiberCard S f y :=
          sum_le_sum aboveThreshold
        _ = N * (∑ y ∈ high.image f, projectionFiberCard S f y) := (mul_sum _ _ _).symm
        _ ≤ N*K := by
          apply Nat.mul_le_mul_left
          rw [show (∑ y ∈ high.image f, projectionFiberCard S f y) =
            (S.filter fun e => f e ∈ high.image f).card from sum_card_fiberwise_eq_card_filter S _ f]
          exact card_filter_le _ _
    have highBound (y : A) : (high.image f).card * projectionFiberCard high f y ≤ 2^(a-j)*K := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^j)
      calc
        2^j*((high.image f).card*projectionFiberCard high f y) ≤ N*projectionFiberCard S f y := by
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul summed (projectionFiberCard_mono highSub f y)
        _ ≤ 2^a*K := uniform y
        _ = 2^j*(2^(a-j)*K) := by
          rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.div_le_self a 2)]
    intro y
    calc
      _ ≤ 2^(a-j)*K := highBound y
      _ ≤ 2^(a-j+1)*high.card := by
        rw [pow_succ, Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ highHalf
      _ ≤ 2^(a/2+2)*high.card :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by dsimp [j]; omega))

private theorem two_projection_weak_uniform_step {S : Finset E} (nonempty : S.Nonempty)
    (f : E → A) (g : E → B) (a : ℕ)
    (first : ProjectionWeakUniform S f (2^a)) (second : ProjectionWeakUniform S g (2^a)) :
    ∃ T ⊆ S, S.card ≤ 4*T.card ∧
      ProjectionWeakUniform T f (2^(a/2+3)) ∧ ProjectionWeakUniform T g (2^(a/2+3)) := by
  obtain ⟨R,rSub,rMass,fUniform⟩ := projection_weak_uniform_step nonempty f a first
  have rNonempty : R.Nonempty := card_pos.mp (by have pos := card_pos.mpr nonempty; omega)
  have gUniform : ProjectionWeakUniform R g (2^(a+1)) := by
    simpa only [pow_succ, Nat.mul_comm (2^a) 2] using second.restrict_half rSub rMass
  obtain ⟨T,tSub,tMass,gT⟩ := projection_weak_uniform_step rNonempty g (a+1) gUniform
  refine ⟨T,tSub.trans rSub,by omega,?_,?_⟩
  · rw [show a/2+3 = (a/2+2)+1 by omega, pow_succ, Nat.mul_comm (2^(a/2+2)) 2]
    exact fUniform.restrict_half tSub tMass
  · exact gT.mono_scale (Nat.pow_le_pow_right (by decide) (by omega))

private theorem iterate_two_projection_weak_uniform (f : E → A) (g : E → B)
    (h a : ℕ) {S : Finset E} (nonempty : S.Nonempty) (aFit : a < 2^h)
    (first : ProjectionWeakUniform S f (2^(a+6))) (second : ProjectionWeakUniform S g (2^(a+6))) :
    ∃ T ⊆ S, S.card ≤ 4^h*T.card ∧ ProjectionWeakUniform T f 64 ∧ ProjectionWeakUniform T g 64 := by
  induction h generalizing a S with
  | zero =>
    have aZero : a = 0 := by simpa using aFit
    subst a
    exact ⟨S,subset_rfl,by simp,first,second⟩
  | succ h ih =>
    obtain ⟨R,rSub,rMass,rFirst,rSecond⟩ :=
      two_projection_weak_uniform_step nonempty f g (a+6) first second
    have rNonempty : R.Nonempty := card_pos.mp (by have pos := card_pos.mpr nonempty; omega)
    have expon : (a+6)/2+3 = a/2+6 := by omega
    rw [expon] at rFirst rSecond
    have aFit' : a/2 < 2^h := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using aFit)
    obtain ⟨T,tSub,tMass,tFirst,tSecond⟩ := ih (a/2) rNonempty aFit' rFirst rSecond
    refine ⟨T,tSub.trans rSub,rMass.trans ?_,tFirst,tSecond⟩
    rw [pow_succ,Nat.mul_comm (4^h) 4, Nat.mul_assoc]
    exact Nat.mul_le_mul_left 4 tMass

private theorem projectionWeakUniform_of_card_le {S : Finset E} (f : E → A) {bound : ℕ}
    (fits : S.card ≤ bound) : ProjectionWeakUniform S f bound := by
  intro y
  exact Nat.mul_le_mul (card_image_le.trans fits) (card_filter_le _ _)

/-- The two-coordinate case of weak uniformization retains at least
one over four times the squared binary-log count of the mass. -/
theorem exists_two_projection_weak_uniform_subset (S : Finset E) (nonempty : S.Nonempty)
    (f : E → A) (g : E → B) :
    ∃ T ⊆ S, S.card ≤ (4*(Nat.log 2 S.card+1)^2)*T.card ∧
      ProjectionWeakUniform T f 64 ∧ ProjectionWeakUniform T g 64 := by
  let a := Nat.log 2 S.card+1
  let h := Nat.log 2 a+1
  have aPos : 0<a := by dsimp [a]; omega
  have fits : a < 2^h := Nat.lt_pow_succ_log_self (by decide) _
  have cardCap : S.card ≤ 2^(a+6) :=
    (Nat.lt_pow_succ_log_self (by decide) _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨T,subset',mass,first,second⟩ :=
    iterate_two_projection_weak_uniform f g h a nonempty fits
      (projectionWeakUniform_of_card_le f cardCap) (projectionWeakUniform_of_card_le g cardCap)
  refine ⟨T,subset', mass.trans (Nat.mul_le_mul_right _ ?_),first,second⟩
  have power : 2^h ≤ 2*a := by
    change 2^(Nat.log 2 a+1) ≤ 2*a
    rw [pow_succ, Nat.mul_comm (2^Nat.log 2 a) 2]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 aPos.ne')
  calc
    4^h = (2^h)^2 := by change (2^2)^h = (2^h)^2; rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ (2*a)^2 := Nat.pow_le_pow_left power _
    _ = 4*a^2 := by ring


section OrderedPaths

variable {I V : Type*} [LinearOrder I] [Fintype I] [LinearOrder V] [Fintype V]

private theorem projectionFiberCard_row (paths : I → List V) (i : I) :
    projectionFiberCard (pieceIncidences paths univ) Prod.fst i = (paths i).toFinset.card := by
  classical
  let embed : V ↪ I × V := ⟨fun v => (i,v),fun _ _ equal => congrArg Prod.snd equal⟩
  have eq : (pieceIncidences paths univ).filter (fun e => e.1=i) = (paths i).toFinset.map embed := by
    ext ⟨j,v⟩
    simp only [mem_filter,mem_pieceIncidences,mem_univ,true_and,mem_map,List.mem_toFinset]
    change (v ∈ paths j ∧ j=i) ↔ ∃ x, x ∈ paths i ∧ (i,x)=(j,v)
    constructor
    · rintro ⟨on,rfl⟩
      exact ⟨v,on,rfl⟩
    · rintro ⟨x,on,equal⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj equal
      exact ⟨on,rfl⟩
  rw [projectionFiberCard,eq,card_map]

omit [LinearOrder I] in
private theorem projectionFiberCard_vertex (paths : I → List V) (v : V) :
    projectionFiberCard (pieceIncidences paths univ) Prod.snd v =
      (occurrences (fun i => (paths i).toFinset) v).card := by
  classical
  let embed : I ↪ I × V := ⟨fun i => (i,v),fun _ _ equal => congrArg Prod.fst equal⟩
  have eq : (pieceIncidences paths univ).filter (fun e => e.2=v) =
      (occurrences (fun i => (paths i).toFinset) v).map embed := by
    ext ⟨i,w⟩
    simp only [mem_filter,mem_pieceIncidences,mem_univ,true_and,mem_map,mem_occurrences,List.mem_toFinset]
    change (w ∈ paths i ∧ w=v) ↔ ∃ j, v ∈ paths j ∧ (j,v)=(i,w)
    constructor
    · rintro ⟨on,rfl⟩
      exact ⟨i,on,rfl⟩
    · rintro ⟨j,on,equal⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj equal
      exact ⟨on,rfl⟩
  rw [projectionFiberCard,eq,card_map]

/-- Both output means use the size of the surviving family. -/
def outputAverageCapsWithFactor (c : ℝ) (paths : I → List V) : Prop :=
  let M : ℕ := ∑ i, (paths i).length
  let d : ℝ := (M : ℝ) / Fintype.card V
  let l : ℝ := (M : ℝ) / Fintype.card I
  (∀ v, d/c ≤ (occurrences (fun i => (paths i).toFinset) v).card ∧
    ((occurrences (fun i => (paths i).toFinset) v).card : ℝ) ≤ c*d) ∧
  (∀ i, l/c ≤ (paths i).length ∧ ((paths i).length : ℝ) ≤ c*l)

private theorem average_bounds_of_width {X : Type*} [Fintype X] (values : X → ℕ) (w : ℝ)
    {c : ℝ} (positive : 0<c) (bounds : ∀ x, w/c ≤ values x ∧ (values x : ℝ) ≤ w) (x : X) :
    let avg : ℝ := ((∑ y, values y : ℕ) : ℝ) / Fintype.card X
    avg/c ≤ values x ∧ (values x : ℝ) ≤ c*avg := by
  let N := Fintype.card X
  have nPos : (0 : ℝ) < N := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have lower : (w/c)*N ≤ ((∑ y, values y : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    calc
      _ = ∑ _y : X, w/c := by simp [nsmul_eq_mul,N,mul_comm]
      _ ≤ _ := sum_le_sum (fun y _ => (bounds y).1)
  have upper : ((∑ y, values y : ℕ) : ℝ) ≤ w*N := by
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _y : X, w := sum_le_sum (fun y _ => (bounds y).2)
      _ = _ := by simp [nsmul_eq_mul,N,mul_comm]
  have lo := (le_div_iff₀ nPos).mpr lower
  have hi := (div_le_iff₀ nPos).mpr upper
  exact ⟨(div_le_div_of_nonneg_right hi positive.le).trans (bounds x).1,
    (bounds x).2.trans ((div_le_iff₀' positive).mp lo)⟩

/-- At every cutoff, subsequence restriction and peeling give a witness
inside both budgets with all four output-average bounds at factor 256.
The loss is at most eight times the squared binary-log count of the mass. -/
theorem regularization_list_output_average_polylogarithmic {n p k : ℕ} (half : Bool)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (positive : 0 < ∑ i, (paths i).length) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      (∑ i, (paths i).length) ≤ (8*(Nat.log 2 (∑ i, (paths i).length)+1)^2)*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ ∑ i, (paths i).length ∧ outputAverageCapsWithFactor 256 clean := by
  classical
  let S := pieceIncidences paths univ
  let M := ∑ i, (paths i).length
  have sCard : S.card = M := pieceIncidences_card simple univ
  have present : S.Nonempty := card_pos.mp (sCard.symm ▸ positive)
  obtain ⟨T,subsetT,retained,rowsSmall,verticesSmall⟩ :=
    exists_two_projection_weak_uniform_subset S present Prod.fst Prod.snd
  let K := T.card
  have kPos : 0<K := by
    by_contra! empty
    have zero : T.card=0 := by omega
    rw [zero,mul_zero] at retained
    exact (card_pos.mpr present).not_ge retained
  let A := T.image Prod.snd
  let B := T.image Prod.fst
  have aPos : (0:ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr ((card_pos.mp kPos).image _))
  have bPos : (0:ℝ) < B.card := Nat.cast_pos.mpr (card_pos.mpr ((card_pos.mp kPos).image _))
  let kept := erasePieceIncidences paths (S \ T)
  have sub (i : Fin p) : (kept i).Sublist (paths i) := erasePieceIncidences_sublist _ _ _
  have keptSimple (i : Fin p) : (kept i).Nodup := (sub i).nodup (simple i)
  have inside : pieceIncidences kept univ = T := by
    dsimp only [kept]
    rw [pieceIncidences_erase,show pieceIncidences paths univ = S from rfl,sdiff_sdiff_right_self]
    exact inter_eq_right.mpr subsetT
  have rowFiber (i : Fin p) : projectionFiberCard T Prod.fst i = (kept i).length := by
    rw [← inside,projectionFiberCard_row,List.toFinset_card_of_nodup (keptSimple _)]
  have vertexFiber (v : Fin n) : projectionFiberCard T Prod.snd v =
      (occurrences (fun i => (kept i).toFinset) v).card := by
    rw [← inside,projectionFiberCard_vertex]
  let Z (i : Fin p) := (kept i).toFinset
  have contained (i : Fin p) : Z i ⊆ A := by
    intro v member
    have edge : (i,v) ∈ pieceIncidences kept univ :=
      mem_pieceIncidences.mpr ⟨mem_univ _,List.mem_toFinset.mp member⟩
    exact mem_image_of_mem Prod.snd (show (i,v) ∈ T from inside ▸ edge)
  have beforeMass : (∑ i : B, (rectanglePaths Z A B i).card) = K := by
    calc
      _ = ∑ i : B, projectionFiberCard T Prod.fst i.val := by
        apply sum_congr rfl
        intro i _
        rw [rowFiber, ← restrictListPaths_toFinset]
        change (restrictListPath (kept i.val) A).toFinset.card = _
        rw [List.toFinset_card_of_nodup (restrictListPath_nodup (keptSimple i.val) A)]
        rw [restrictListPath_length (keptSimple i.val),inter_eq_left.mpr (contained _),
          List.toFinset_card_of_nodup (keptSimple _)]
      _ = ∑ i ∈ B, projectionFiberCard T Prod.fst i := B.sum_coe_sort _
      _ = K := (card_eq_sum_card_image Prod.fst T).symm
  let D : ℝ := 64*(K:ℝ)/A.card
  let L : ℝ := 64*(K:ℝ)/B.card
  have degreeUpper (v : Fin n) : ((occurrences Z v).card : ℝ) ≤ D := by
    apply (le_div_iff₀ aPos).mpr
    have bound := verticesSmall v
    rw [vertexFiber] at bound
    exact_mod_cast (Nat.mul_comm _ _ ▸ bound)
  have lengthUpper (i : Fin p) : ((kept i).length : ℝ) ≤ L := by
    apply (le_div_iff₀ bPos).mpr
    have bound := rowsSmall i
    rw [rowFiber] at bound
    exact_mod_cast (Nat.mul_comm _ _ ▸ bound)
  have dNonneg : 0 ≤ D/256 := by dsimp [D]; positivity
  have lNonneg : 0 ≤ L/256 := by dsimp [L]; positivity
  obtain ⟨C,cSub,J,jSub,lower,minDeg,minLen⟩ := rectanglePaths_prune Z A B dNonneg lNonneg
  have dCost : D/256*A.card = (K:ℝ)/4 := by
    dsimp [D]
    field_simp
    ring
  have lCost : L/256*B.card = (K:ℝ)/4 := by
    dsimp [L]
    field_simp
    ring
  rw [beforeMass,dCost,lCost] at lower
  let restricted := restrictListPaths kept C J
  have restrictedSimple (i : J) : (restricted i).Nodup := restrictListPath_nodup (keptSimple i.val) C
  have keptAllowed := localOrderAdmissible_of_sublist simple sub allowed
  have restrictedAllowed : localOrderAdmissible half k restricted := by
    cases half
    · exact restrictListPaths_fullFree keptSimple keptAllowed C J
    · exact restrictListPaths_halfFree keptSimple keptAllowed C J
  have marks : (fun i => (restricted i).toFinset) = rectanglePaths Z C J :=
    funext (restrictListPaths_toFinset kept C J)
  have size (i : J) : (restricted i).length = (rectanglePaths Z C J i).card := by
    rw [← List.toFinset_card_of_nodup (restrictedSimple i),congrFun marks i]
  have mass : (∑ i : J, (restricted i).length) = ∑ i : J, (rectanglePaths Z C J i).card :=
    sum_congr rfl fun i _ => size i
  have degBounds (v : C) : D/256 ≤ (occurrences (fun i => (restricted i).toFinset) v).card ∧
      ((occurrences (fun i => (restricted i).toFinset) v).card : ℝ) ≤ D := by
    rw [marks]
    exact ⟨minDeg v,(Nat.cast_le.mpr (rectanglePaths_degree_le Z C J v)).trans (degreeUpper v.val)⟩
  have lenBounds (i : J) : L/256 ≤ (restricted i).length ∧ ((restricted i).length : ℝ) ≤ L := by
    have fits : (restricted i).length ≤ (kept i.val).length := by
      change (restrictListPath (kept i.val) C).length ≤ _
      rw [restrictListPath_length (keptSimple i.val)]
      exact (card_le_card inter_subset_left).trans (List.toFinset_card_le _)
    exact ⟨by rw [size]; exact minLen i,(Nat.cast_le.mpr fits).trans (lengthUpper i.val)⟩
  have degreeMass : (∑ v, (occurrences (fun i => (restricted i).toFinset) v).card) =
      ∑ i, (restricted i).length := by
    rw [sum_occurrences]
    exact sum_congr rfl (fun i _ => List.toFinset_card_of_nodup (restrictedSimple i))
  have caps : outputAverageCapsWithFactor 256 restricted := by
    refine ⟨?_,average_bounds_of_width (fun i => (restricted i).length) L (by norm_num) lenBounds⟩
    intro v
    have atV := average_bounds_of_width
      (c := 256) (fun v => (occurrences (fun i => (restricted i).toFinset) v).card) D (by norm_num) degBounds v
    rw [degreeMass] at atV
    exact atV
  obtain ⟨cleanSimple,cleanLegal,cleanMass,degrees,lengths⟩ :=
    relabelListPathsFin_spec restricted restrictedSimple restrictedAllowed
  let clean := relabelListPathsFin restricted
  have cleanCaps : outputAverageCapsWithFactor 256 clean := by
    unfold outputAverageCapsWithFactor at caps ⊢
    simp only [clean,cleanMass,Fintype.card_fin]
    exact ⟨fun v => by rw [degrees]; exact caps.1 _,
      fun i => by rw [lengths]; exact caps.2 _⟩
  have halfMass : K ≤ 2*(∑ i, (clean i).length) := by
    rw [cleanMass,mass]
    exact_mod_cast (show (K:ℝ) ≤ 2*((∑ i : J, (rectanglePaths Z C J i).card : ℕ):ℝ) by linarith only [lower])
  refine ⟨Fintype.card C,?_,Fintype.card J,?_,clean,cleanSimple,cleanLegal,?_,?_,cleanCaps⟩
  · simpa only [Fintype.card_coe, Fintype.card_fin] using (card_le_card cSub).trans (card_le_univ A)
  · simpa only [Fintype.card_coe, Fintype.card_fin] using (card_le_card jSub).trans (card_le_univ B)
  · change M ≤ _
    rw [sCard] at retained
    exact retained.trans (by
      have bound := Nat.mul_le_mul_left (4*(Nat.log 2 M+1)^2) halfMass
      convert bound using 1
      ring)
  · rw [cleanMass,mass]
    apply (rectanglePaths_mass_le Z C J).trans
    have counted := pieceIncidences_card keptSimple univ
    rw [inside] at counted
    have massEq : (∑ i, (Z i).card) = T.card := by
      simpa only [Z,List.toFinset_card_of_nodup,keptSimple] using counted.symm
    rw [massEq]
    exact (card_le_card subsetT).trans_eq sCard

omit [LinearOrder I] in
private theorem outputAverageCapsWithFactor_of_four {paths : I → List V}
    (caps : listOutputAverageCaps paths) : outputAverageCapsWithFactor 256 paths := by
  constructor
  · intro v
    obtain ⟨lower,upper⟩ := caps.1 v
    have positive : (0:ℝ) ≤ (↑(∑ i, (paths i).length : ℕ) / Fintype.card V) := by positivity
    exact ⟨(div_le_div_of_nonneg_left positive (by norm_num) (by norm_num)).trans lower,
      upper.trans (mul_le_mul_of_nonneg_right (by norm_num) positive)⟩
  · intro i
    obtain ⟨lower,upper⟩ := caps.2 i
    have positive : (0:ℝ) ≤ (↑(∑ j, (paths j).length : ℕ) / Fintype.card I) := by positivity
    exact ⟨(div_le_div_of_nonneg_left positive (by norm_num) (by norm_num)).trans lower,
      upper.trans (mul_le_mul_of_nonneg_right (by norm_num) positive)⟩

local notation "Before" => SourceAudit.BeforeIn

/-- With a cutoff of at least two, the logarithmic-square loss also
gives a distinct nonempty witness at factor 256 in either mode. -/
theorem regularization_literal_output_average_polylogarithmic {n p k : ℕ} (half : Bool)
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths) (present : ∀ i, paths i ≠ [])
    (simple : ∀ i, (paths i).Nodup) (allowed : localOrderAdmissible half k paths)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      localOrderAdmissible half k clean ∧
      M ≤ (9216*(Nat.log 2 M+1)^2)*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ outputAverageCapsWithFactor 256 clean := by
  let M := ∑ i, (paths i).length
  let R := 8*(Nat.log 2 M+1)^2
  have halfFree {v q : ℕ} {rows : Fin q → List (Fin v)}
      (legal : localOrderAdmissible half k rows) : HalfBridgeFree (Before rows) k := by
    cases half
    · exact (show BridgeFree (Before rows) k from legal).halfFree
    · exact legal
  obtain ⟨v,vFits,q,qFits,rows,rowsSimple,rowsAllowed,mass,upper,caps⟩ :=
    regularization_list_output_average_polylogarithmic half paths simple allowed (hn.trans_le dense)
  let K := ∑ i, (rows i).length
  by_cases long : ∀ i, 2 ≤ (rows i).length
  · have rowsDistinct := nontrivial_halfFree_paths_injective rowsSimple long two (halfFree rowsAllowed)
    have rowPresent (i : Fin q) : rows i ≠ [] :=
      List.length_pos_iff.mp (zero_lt_two.trans_le (long i))
    have bigger : R ≤ 9216*(Nat.log 2 M+1)^2 := Nat.mul_le_mul_right _ (by decide)
    exact ⟨v,vFits,q,qFits,rows,rowsDistinct,fun i => ⟨rowPresent i,rowsSimple i⟩,
      rowsAllowed,mass.trans (Nat.mul_le_mul_right _ bigger),upper,caps⟩
  push Not at long
  obtain ⟨i,short⟩ := long
  have qPos : 0 < (q:ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  have lower := (caps.2 i).1
  change ((K:ℝ)/(Fintype.card (Fin q):ℝ))/256 ≤ ((rows i).length:ℝ) at lower
  rw [Fintype.card_fin] at lower
  have len : ((rows i).length:ℝ) ≤ 1 := by exact_mod_cast (show (rows i).length ≤ 1 by omega)
  have avg : (K:ℝ)/(q:ℝ) ≤ 256 := by linarith
  have kSmall : K ≤ 256*q := by exact_mod_cast (div_le_iff₀ qPos).mp avg
  have mSmall : M ≤ (4*(64*R))*p := calc
    _ ≤ R*K := mass
    _ ≤ R*(256*q) := Nat.mul_le_mul_left _ kSmall
    _ ≤ R*(256*p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ qFits)
    _ = _ := by ring
  have pSmall : p ≤ n*n := by
    simpa only [pow_two] using distinctPathCount_le_square paths distinct present simple two (halfFree allowed)
  have pMass : p ≤ M := by
    calc
      _ = ∑ _i : Fin p, (1:ℕ) := by simp
      _ ≤ _ := sum_le_sum (fun i _ => List.length_pos_of_ne_nil (present i))
  obtain ⟨v',vCap,q',qCap,witness,wDistinct,wPresent,wSimple,wFree,wMass,wUpper,wCaps⟩ :=
    outputAverage_distinct_sparse hn hp dense pMass pSmall mSmall (k := k)
  have wAllowed : localOrderAdmissible half k witness := by cases half; exacts [wFree,wFree.halfFree]
  have coeff : 18*(64*R) = 9216*(Nat.log 2 M+1)^2 := by dsimp [R]; ring
  exact ⟨v',vCap,q',qCap,witness,wDistinct,fun i => ⟨wPresent i,wSimple i⟩,wAllowed,
    coeff ▸ wMass,wUpper,outputAverageCapsWithFactor_of_four wCaps⟩

end OrderedPaths

end OnlineReachabilityPreservers
