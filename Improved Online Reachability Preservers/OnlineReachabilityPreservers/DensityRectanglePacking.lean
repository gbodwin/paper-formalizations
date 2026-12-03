import OnlineReachabilityPreservers.DensityRectangleCleaning

/-! Disjoint incidence rectangles with comparable means and pooled caps. -/

namespace OnlineReachabilityPreservers

open Finset

variable {L R U E : Type*} [DecidableEq L] [DecidableEq R] [DecidableEq U]

private theorem mean_le_of_fiber_upper (S : Finset E) (f : E → U) {A : Finset U}
    (positive : 0 < A.card) (support : ∀ e ∈ S, f e ∈ A) (cap : ℝ)
    (bounded : ∀ a ∈ A, (projectionFiberCard S f a:ℝ) ≤ cap) :
    (S.card:ℝ)/A.card ≤ cap := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr positive)).mpr
  have count : S.card = ∑ a ∈ A, projectionFiberCard S f a :=
    card_eq_sum_card_fiberwise support
  have countR : (S.card:ℝ) = ∑ a ∈ A, (projectionFiberCard S f a:ℝ) := by exact_mod_cast count
  rw [countR]
  calc
    _ ≤ ∑ _ ∈ A, cap := sum_le_sum bounded
    _ = _ := by simp [mul_comm]

private theorem density_mean_floor {refL refR left right : ℝ}
    (refPos : 0 < refR) (leftNonneg : 0 ≤ left) (rightUpper : right ≤ 64*refR)
    (product : (refL/2)*(refR/2) ≤ left*right) :
    refL/256 ≤ left := by
  apply (mul_le_mul_iff_left₀ (show 0 < 64*refR by positivity)).mp
  calc
    (refL/256)*(64*refR) = (refL/2)*(refR/2) := by ring
    _ ≤ left*right := product
    _ ≤ left*(64*refR) := mul_le_mul_of_nonneg_left rightUpper leftNonneg

/-- Every residual that retains half the mass of a weakly uniform,
sufficiently dense incidence set has a rectangle eligible for relative
caps. The final averages remain within fixed absolute scales. -/
theorem exists_relative_cap_piece_in_residual (T remaining : Finset (L × R)) (A : Finset L) (B : Finset R)
    (positive : T.Nonempty) (sub : remaining ⊆ T) (halfMass : T.card ≤ 2*remaining.card)
    (remainingSupport : ∀ e ∈ remaining, e.1 ∈ A ∧ e.2 ∈ B)
    (largeL : 25600 ≤ (T.card:ℝ)/A.card) (largeR : 25600 ≤ (T.card:ℝ)/B.card)
    (degreeCap : ∀ a, (projectionFiberCard T Prod.fst a:ℝ) ≤ 64*((T.card:ℝ)/A.card))
    (lengthCap : ∀ b, (projectionFiberCard T Prod.snd b:ℝ) ≤ 64*((T.card:ℝ)/B.card)) :
    ∃ C ⊆ A, ∃ D ⊆ B, ∃ kept ⊆ incidenceRectangle remaining C D, kept.Nonempty ∧
      (T.card:ℝ)/A.card/512 ≤ (kept.card:ℝ)/C.card ∧ (T.card:ℝ)/B.card/512 ≤ (kept.card:ℝ)/D.card ∧
      (∀ a ∈ C, (4/15:ℝ)*(kept.card:ℝ)/C.card ≤ projectionFiberCard kept Prod.fst a ∧
        (projectionFiberCard kept Prod.fst a:ℝ) ≤ (15/4:ℝ)*((kept.card:ℝ)/C.card)) ∧
      (∀ b ∈ D, (4/15:ℝ)*(kept.card:ℝ)/D.card ≤ projectionFiberCard kept Prod.snd b ∧
        (projectionFiberCard kept Prod.snd b:ℝ) ≤ (15/4:ℝ)*((kept.card:ℝ)/D.card)) := by
  classical
  have halfPos : 0 < remaining.card := by have h := card_pos.mpr positive; omega
  have initial : incidenceRectangle remaining A B = remaining := by
    ext e
    rw [mem_incidenceRectangle]
    exact ⟨And.left,fun on => ⟨on,remainingSupport e on⟩⟩
  obtain ⟨A',aSub,B',bSub,present,score,square,clipped,clippedSub,clipRetains,aCap,bCap⟩ :=
    exists_maximum_density_rectangle_with_clipping remaining (initial.symm ▸ card_pos.mp halfPos)
  let P := incidenceRectangle remaining A' B'
  obtain ⟨x,on⟩ := present
  have inA : 0 < A'.card := card_pos.mpr ⟨x.1,(mem_incidenceRectangle.mp on).2.1⟩
  have inB : 0 < B'.card := card_pos.mpr ⟨x.2,(mem_incidenceRectangle.mp on).2.2⟩
  have aPos : (0:ℝ) < A.card := Nat.cast_pos.mpr (inA.trans_le (card_le_card aSub))
  have bPos : (0:ℝ) < B.card := Nat.cast_pos.mpr (inB.trans_le (card_le_card bSub))
  have tPos : (0:ℝ) < T.card := Nat.cast_pos.mpr (card_pos.mpr positive)
  rw [initial] at score
  have scaled : (T.card:ℝ)/2 ≤ remaining.card := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    rw [mul_comm]
    exact_mod_cast halfMass
  have product : ((T.card:ℝ)/A.card/2)*((T.card:ℝ)/B.card/2) ≤
      ((P.card:ℝ)/A'.card)*((P.card:ℝ)/B'.card) := by
    calc
      _ = ((T.card:ℝ)/2)^2/((A.card:ℝ)*(B.card:ℝ)) := by ring
      _ ≤ (remaining.card:ℝ)^2/((A.card:ℝ)*(B.card:ℝ)) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) scaled 2) (by positivity)
      _ ≤ (P.card:ℝ)^2/((A'.card:ℝ)*(B'.card:ℝ)) := score
      _ = _ := by ring
  have pSub : P ⊆ T := (incidenceRectangle_subset _ _ _).trans sub
  have firstUpper : (P.card:ℝ)/A'.card ≤ 64*((T.card:ℝ)/A.card) := by
    apply mean_le_of_fiber_upper P Prod.fst inA (fun _ e => (mem_incidenceRectangle.mp e).2.1)
    intro a _
    exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ pSub))).trans (degreeCap a)
  have secondUpper : (P.card:ℝ)/B'.card ≤ 64*((T.card:ℝ)/B.card) := by
    apply mean_le_of_fiber_upper P Prod.snd inB (fun _ e => (mem_incidenceRectangle.mp e).2.2)
    intro b _
    exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ pSub))).trans (lengthCap b)
  have firstFloor : (T.card:ℝ)/A.card/256 ≤ (P.card:ℝ)/A'.card :=
    density_mean_floor (div_pos tPos bPos) (by positivity) secondUpper product
  have secondFloor : (T.card:ℝ)/B.card/256 ≤ (P.card:ℝ)/B'.card :=
    density_mean_floor (div_pos tPos aPos) (by positivity) firstUpper (by simpa only [mul_comm] using product)
  have firstLarge : 100 ≤ (P.card:ℝ)/A'.card := by linarith only [largeL,firstFloor]
  have secondLarge : 100 ≤ (P.card:ℝ)/B'.card := by linarith only [largeR,secondFloor]
  obtain ⟨C,cSub,D,dSub,retained,cCaps,dCaps⟩ := clipped_density_rectangle_relative_caps P clipped A' B'
    ⟨x,on⟩ clippedSub (fun _ h => (mem_incidenceRectangle.mp h).2)
    square clipRetains aCap bCap firstLarge secondLarge
  let kept := incidenceRectangle clipped C D
  have into : kept ⊆ incidenceRectangle remaining C D := by
    intro e member
    obtain ⟨here,l,r⟩ := mem_incidenceRectangle.mp member
    exact mem_incidenceRectangle.mpr ⟨incidenceRectangle_subset _ _ _ (clippedSub here),l,r⟩
  have pPos : (0:ℝ) < P.card := Nat.cast_pos.mpr (card_pos.mpr ⟨x,on⟩)
  have kPos : (0:ℝ) < kept.card := (by positivity : 0 < (67/125:ℝ)*P.card).trans_le retained
  have kNonempty : kept.Nonempty := card_pos.mp (by exact_mod_cast kPos)
  obtain ⟨e,edge⟩ := kNonempty
  have final_mean {oldCount newCount : ℕ} (pos : (0:ℝ) < newCount) (limit : newCount ≤ oldCount)
      (initialScale : ℝ) (scaleNonneg : 0 ≤ initialScale)
      (floor : initialScale/256 ≤ (P.card:ℝ)/oldCount) :
      initialScale/512 ≤ (kept.card:ℝ)/newCount := calc
    _ ≤ (67/125:ℝ)*(initialScale/256) := by linarith only [scaleNonneg]
    _ ≤ (67/125:ℝ)*((P.card:ℝ)/oldCount) := mul_le_mul_of_nonneg_left floor (by norm_num)
    _ = ((67/125:ℝ)*P.card)/oldCount := by rw [mul_div_assoc]
    _ ≤ ((67/125:ℝ)*P.card)/newCount := div_le_div_of_nonneg_left (by positivity) pos
      (Nat.cast_le.mpr limit)
    _ ≤ _ := div_le_div_of_nonneg_right retained pos.le
  have cPos : (0:ℝ) < C.card := Nat.cast_pos.mpr (card_pos.mpr ⟨e.1,(mem_incidenceRectangle.mp edge).2.1⟩)
  have dPos : (0:ℝ) < D.card := Nat.cast_pos.mpr (card_pos.mpr ⟨e.2,(mem_incidenceRectangle.mp edge).2.2⟩)
  exact ⟨C,cSub.trans aSub,D,dSub.trans bSub,kept,into,⟨e,edge⟩,
    final_mean cPos (card_le_card cSub) _ (by positivity) firstFloor,
    final_mean dPos (card_le_card dSub) _ (by positivity) secondFloor,cCaps,dCaps⟩

/-- Removing both supports of one chosen piece decreases the residual
and spends at most 65536 times the mass retained in the piece. -/
theorem removal_cost_of_relative_cap_piece (T remaining kept : Finset (L × R))
    (C : Finset L) (D : Finset R) (sub : remaining ⊆ T)
    (chosen : kept ⊆ incidenceRectangle remaining C D) (present : kept.Nonempty)
    (refL refR : ℝ)
    (floorL : refL/512 ≤ (kept.card:ℝ)/C.card) (floorR : refR/512 ≤ (kept.card:ℝ)/D.card)
    (upperL : ∀ a, (projectionFiberCard T Prod.fst a:ℝ) ≤ 64*refL)
    (upperR : ∀ b, (projectionFiberCard T Prod.snd b:ℝ) ≤ 64*refR) :
    let reduced := remaining.filter (fun e => e.1 ∉ C ∧ e.2 ∉ D)
    reduced.card < remaining.card ∧ remaining.card ≤ reduced.card+65536*kept.card := by
  classical
  let hitL := remaining.filter (fun e => e.1 ∈ C)
  let hitR := remaining.filter (fun e => e.2 ∈ D)
  let hits := hitL ∪ hitR
  have inside : hits ⊆ remaining := union_subset (filter_subset ..) (filter_subset ..)
  have eq : remaining.filter (fun e => e.1 ∉ C ∧ e.2 ∉ D) = remaining \ hits := by
    ext e
    simp only [hitL,hitR,hits,mem_filter,mem_sdiff,mem_union]
    tauto
  obtain ⟨e,on⟩ := present
  obtain ⟨original,inC,inD⟩ := mem_incidenceRectangle.mp (chosen on)
  have cPos : 0 < C.card := card_pos.mpr ⟨e.1,inC⟩
  have dPos : 0 < D.card := card_pos.mpr ⟨e.2,inD⟩
  have hitPos : 0 < hits.card := card_pos.mpr ⟨e,mem_union_left _ (mem_filter.mpr ⟨original,inC⟩)⟩
  have split := card_sdiff_add_card_eq_card inside
  rw [eq]
  refine ⟨by omega,?_⟩
  have amountL := mean_le_of_fiber_upper hitL Prod.fst cPos (fun _ h => (mem_filter.mp h).2) (64*refL)
    (fun a _ => (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ ((filter_subset ..).trans sub)))).trans (upperL a))
  have amountR := mean_le_of_fiber_upper hitR Prod.snd dPos (fun _ h => (mem_filter.mp h).2) (64*refR)
    (fun b _ => (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ ((filter_subset ..).trans sub)))).trans (upperR b))
  have hitBoundL : hitL.card ≤ 32768*kept.card := by
    have countPositive : (0:ℝ) < C.card := Nat.cast_pos.mpr cPos
    have cost := (div_le_iff₀ countPositive).mp amountL
    have pay := (le_div_iff₀ countPositive).mp floorL
    exact_mod_cast (show (hitL.card:ℝ) ≤ 32768*(kept.card:ℝ) by linarith only [cost,pay])
  have hitBoundR : hitR.card ≤ 32768*kept.card := by
    have countPositive : (0:ℝ) < D.card := Nat.cast_pos.mpr dPos
    have cost := (div_le_iff₀ countPositive).mp amountR
    have pay := (le_div_iff₀ countPositive).mp floorR
    exact_mod_cast (show (hitR.card:ℝ) ≤ 32768*(kept.card:ℝ) by linarith only [cost,pay])
  have atMost := card_union_le (s := hitL) (t := hitR)
  change hits.card ≤ hitL.card+hitR.card at atMost
  omega

structure RelativeCapPiece (L R : Type*) where
  left : Finset L
  right : Finset R
  kept : Finset (L × R)
  deriving DecidableEq

def RelativeCapPiece.Caps (p : RelativeCapPiece L R) : Prop :=
  (∀ a ∈ p.left, (4/15:ℝ)*(p.kept.card:ℝ)/p.left.card ≤ projectionFiberCard p.kept Prod.fst a ∧
    (projectionFiberCard p.kept Prod.fst a:ℝ) ≤ (15/4:ℝ)*((p.kept.card:ℝ)/p.left.card)) ∧
  (∀ b ∈ p.right, (4/15:ℝ)*(p.kept.card:ℝ)/p.right.card ≤ projectionFiberCard p.kept Prod.snd b ∧
    (projectionFiberCard p.kept Prod.snd b:ℝ) ≤ (15/4:ℝ)*((p.kept.card:ℝ)/p.right.card))
/-- The positive fiber bounds force every supported coordinate to occur. -/
theorem support_of_positive_fibers (S : Finset E) (f : E → U) (A : Finset U)
    (nonempty : S.Nonempty) (lower : ∀ a ∈ A, (4/15:ℝ)*(S.card:ℝ)/A.card ≤ projectionFiberCard S f a) :
    A ⊆ S.image f := by
  intro a on
  have countPos : (0:ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr ⟨a,on⟩)
  have massPos : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr nonempty)
  have fiber : (0:ℝ) < projectionFiberCard S f a := (by positivity : 0 < (4/15:ℝ)*(S.card:ℝ)/A.card).trans_le (lower a on)
  obtain ⟨e,h⟩ := card_pos.mp (Nat.cast_pos.mp fiber)
  obtain ⟨eOn,eq⟩ := mem_filter.mp h
  exact eq ▸ mem_image_of_mem f eOn

/-- Iterating removal yields pieces disjoint on each side. The mass
budget charges each step that occurs before half the initial mass has
been removed. -/
theorem exists_disjoint_relative_cap_pieces_in_residual
    (T : Finset (L × R)) (A : Finset L) (B : Finset R) (positive : T.Nonempty)
    (support : ∀ e ∈ T, e.1 ∈ A ∧ e.2 ∈ B)
    (largeL : 25600 ≤ (T.card:ℝ)/A.card) (largeR : 25600 ≤ (T.card:ℝ)/B.card)
    (degreeCap : ∀ a, (projectionFiberCard T Prod.fst a:ℝ) ≤ 64*((T.card:ℝ)/A.card))
    (lengthCap : ∀ b, (projectionFiberCard T Prod.snd b:ℝ) ≤ 64*((T.card:ℝ)/B.card))
    (residual : Finset (L × R)) (residualSub : residual ⊆ T) :
    ∃ pieces : Finset (RelativeCapPiece L R),
      (pieces : Set (RelativeCapPiece L R)).PairwiseDisjoint RelativeCapPiece.left ∧
      (pieces : Set (RelativeCapPiece L R)).PairwiseDisjoint RelativeCapPiece.right ∧
      (∀ p ∈ pieces, p.kept.Nonempty ∧ p.kept ⊆ incidenceRectangle residual p.left p.right ∧
        p.left ⊆ p.kept.image Prod.fst ∧ p.right ⊆ p.kept.image Prod.snd ∧
        (T.card:ℝ)/A.card/512 ≤ (p.kept.card:ℝ)/p.left.card ∧
        (T.card:ℝ)/B.card/512 ≤ (p.kept.card:ℝ)/p.right.card ∧ p.Caps) ∧
      2*residual.card ≤ T.card+131072*(∑ p ∈ pieces, p.kept.card) := by
  classical
  induction mass : residual.card using Nat.strong_induction_on generalizing residual with
  | h count hind =>
    by_cases halfMass : T.card ≤ 2*residual.card
    · obtain ⟨C,_,D,_,kept,chosen,present,floorL,floorR,cCaps,dCaps⟩ :=
        exists_relative_cap_piece_in_residual T residual A B positive residualSub halfMass
          (fun e on => support e (residualSub on)) largeL largeR degreeCap lengthCap
      let current : RelativeCapPiece L R := ⟨C,D,kept⟩
      let reduced := residual.filter (fun e => e.1 ∉ C ∧ e.2 ∉ D)
      obtain ⟨decrease,charge⟩ := removal_cost_of_relative_cap_piece T residual kept C D
        residualSub chosen present ((T.card:ℝ)/A.card) ((T.card:ℝ)/B.card) floorL floorR degreeCap lengthCap
      change residual.card ≤ reduced.card+65536*kept.card at charge
      have reducedSub : reduced ⊆ residual := filter_subset _ _
      have smaller : reduced.card < count := by rw [← mass]; exact decrease
      obtain ⟨pieces,leftDisjoint,rightDisjoint,properties,budget⟩ := hind reduced.card smaller reduced
        (reducedSub.trans residualSub) rfl
      have apartLeft (p : RelativeCapPiece L R) (on : p ∈ pieces) : Disjoint C p.left := by
        refine disjoint_left.mpr ?_
        intro a ca ain
        obtain ⟨e,onP,eq⟩ := mem_image.mp ((properties p on).2.2.1 ain)
        have inRed := (mem_incidenceRectangle.mp ((properties p on).2.1 onP)).1
        exact (mem_filter.mp inRed).2.1 (eq.symm ▸ ca)
      have apartRight (p : RelativeCapPiece L R) (on : p ∈ pieces) : Disjoint D p.right := by
        refine disjoint_left.mpr ?_
        intro b db bin
        obtain ⟨e,onP,eq⟩ := mem_image.mp ((properties p on).2.2.2.1 bin)
        have inRed := (mem_incidenceRectangle.mp ((properties p on).2.1 onP)).1
        exact (mem_filter.mp inRed).2.2 (eq.symm ▸ db)
      have new : current ∉ pieces := by
        intro on
        obtain ⟨e,member⟩ := present
        have hit := (mem_incidenceRectangle.mp (chosen member)).2.1
        exact (disjoint_left.mp (apartLeft current on) hit) hit
      refine ⟨insert current pieces,?_,?_,?_,?_⟩
      · rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem new]
        exact ⟨leftDisjoint,fun p on => apartLeft p on⟩
      · rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem new]
        exact ⟨rightDisjoint,fun p on => apartRight p on⟩
      · intro p on
        rcases mem_insert.mp on with rfl | old
        · exact ⟨present,chosen,support_of_positive_fibers kept Prod.fst C present (fun a ha => (cCaps a ha).1),
            support_of_positive_fibers kept Prod.snd D present (fun b hb => (dCaps b hb).1),floorL,floorR,cCaps,dCaps⟩
        · obtain ⟨nonempty,into,rest⟩ := properties p old
          refine ⟨nonempty,?_,rest⟩
          intro e member
          obtain ⟨inR,inLeft,inRight⟩ := mem_incidenceRectangle.mp (into member)
          exact mem_incidenceRectangle.mpr ⟨reducedSub inR,inLeft,inRight⟩
      · rw [sum_insert new,← mass]
        change 2*residual.card ≤ T.card+131072*(kept.card+∑ p ∈ pieces, p.kept.card)
        omega
    · refine ⟨∅,by simp,by simp,by simp,?_⟩
      simp
      omega

private theorem exists_average_bin {value scale : ℝ} (positive : 0 < scale)
    (lower : scale ≤ value) (upper : value ≤ 32768*scale) :
    ∃ b : Fin 256, scale*(16/15:ℝ)^b.val ≤ value ∧
      value < scale*(16/15:ℝ)^(b.val+1) := by
  let above (n : ℕ) := value < scale*(16/15:ℝ)^n
  have atEnd : above 256 := by
    apply upper.trans_lt
    rw [mul_comm (32768:ℝ)]
    exact mul_lt_mul_of_pos_left (by norm_num) positive
  have existsAbove : ∃ n, above n := ⟨256,atEnd⟩
  let boundary := Nat.find existsAbove
  have boundary_above : above boundary := Nat.find_spec existsAbove
  have boundary_end : boundary ≤ 256 := Nat.find_min' existsAbove atEnd
  have boundary_pos : 0 < boundary := by
    by_contra! h
    have zero : boundary = 0 := by omega
    have early : value < scale := by simpa only [above,zero,pow_zero,mul_one] using boundary_above
    exact lower.not_gt early
  refine ⟨⟨boundary-1,by omega⟩, ?_, ?_⟩
  · exact le_of_not_gt (Nat.find_min existsAbove (by omega : boundary-1 < boundary))
  · change value < scale*(16/15:ℝ)^((boundary-1)+1)
    rw [Nat.sub_add_cancel boundary_pos]
    exact boundary_above

private theorem exists_heavy_average_bin {P B : Type*} [DecidableEq B] [Fintype B] [Nonempty B]
    (pieces : Finset P) (bin : P → B) (weight : P → ℕ) :
    ∃ b : B, (∑ p ∈ pieces, weight p) ≤ Fintype.card B*(∑ p ∈ pieces.filter (fun p => bin p = b), weight p) := by
  obtain ⟨b,_,largest⟩ := exists_max_image univ (fun b => ∑ p ∈ pieces.filter (fun p => bin p = b), weight p)
    univ_nonempty
  refine ⟨b, ?_⟩
  calc
    _ = ∑ j : B, ∑ p ∈ pieces.filter (fun p => bin p = j), weight p :=
      (sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) weight).symm
    _ ≤ ∑ _ : B, ∑ p ∈ pieces.filter (fun p => bin p = b), weight p := sum_le_sum largest
    _ = _ := by simp

private theorem combine_caps_in_one_bin {P : Type*} [DecidableEq E]
    (pieces : Finset P) (edges : P → Finset E) (side : P → Finset U) (f : E → U)
    (edgesDisjoint : (pieces : Set P).PairwiseDisjoint edges)
    (sidesDisjoint : (pieces : Set P).PairwiseDisjoint side)
    (support : ∀ p ∈ pieces, ∀ e ∈ edges p, f e ∈ side p)
    (positive : ∀ p ∈ pieces, 0 < (side p).card)
    (scale : ℝ) (scaleFits : ∀ p ∈ pieces, scale ≤ ((edges p).card:ℝ)/(side p).card ∧
      ((edges p).card:ℝ)/(side p).card ≤ (16/15:ℝ)*scale)
    (caps : ∀ p ∈ pieces, ∀ a ∈ side p,
      (4/15:ℝ)*((edges p).card:ℝ)/(side p).card ≤ projectionFiberCard (edges p) f a ∧
      (projectionFiberCard (edges p) f a:ℝ) ≤ (15/4:ℝ)*(((edges p).card:ℝ)/(side p).card)) :
    let joined := pieces.biUnion edges
    let allSide := pieces.biUnion side
    ∀ a ∈ allSide,
      ((joined.card:ℝ)/allSide.card)/4 ≤ projectionFiberCard joined f a ∧
      (projectionFiberCard joined f a:ℝ) ≤ 4*((joined.card:ℝ)/allSide.card) := by
  classical
  let joined := pieces.biUnion edges
  let allSide := pieces.biUnion side
  change ∀ a ∈ allSide, ((joined.card:ℝ)/allSide.card)/4 ≤ projectionFiberCard joined f a ∧
    (projectionFiberCard joined f a:ℝ) ≤ 4*((joined.card:ℝ)/allSide.card)
  intro a on
  have combinedPos : (0:ℝ) < allSide.card := Nat.cast_pos.mpr (card_pos.mpr ⟨a,on⟩)
  have combined : scale ≤ (joined.card:ℝ)/allSide.card ∧
      (joined.card:ℝ)/allSide.card ≤ (16/15:ℝ)*scale := by
    have edgeCount : (joined.card:ℝ) = ∑ p ∈ pieces, ((edges p).card:ℝ) := by
      exact_mod_cast card_biUnion edgesDisjoint
    have sideCount : (allSide.card:ℝ) = ∑ p ∈ pieces, ((side p).card:ℝ) := by
      exact_mod_cast card_biUnion sidesDisjoint
    constructor
    · apply (le_div_iff₀ combinedPos).mpr
      rw [edgeCount,sideCount,mul_sum]
      exact sum_le_sum fun p on => (le_div_iff₀ (Nat.cast_pos.mpr (positive p on))).mp (scaleFits p on).1
    · apply (div_le_iff₀ combinedPos).mpr
      rw [edgeCount,sideCount,mul_sum]
      exact sum_le_sum fun p on => (div_le_iff₀ (Nat.cast_pos.mpr (positive p on))).mp (scaleFits p on).2
  obtain ⟨p,inPieces,here⟩ := mem_biUnion.mp on
  have fiber : projectionFiberCard joined f a = projectionFiberCard (edges p) f a := by
    unfold projectionFiberCard
    apply congrArg card
    ext e
    simp only [mem_filter]
    constructor
    · intro h
      obtain ⟨q,qIn,qEdge⟩ := mem_biUnion.mp h.1
      have atQ : a ∈ side q := h.2 ▸ support q qIn e qEdge
      have same : q=p := by
        by_contra apart
        exact (disjoint_left.mp (sidesDisjoint qIn inPieces apart) atQ) here
      exact ⟨same ▸ qEdge,h.2⟩
    · intro h
      exact ⟨mem_biUnion.mpr ⟨p,inPieces,h.1⟩,h.2⟩
  rw [fiber]
  have selected := scaleFits p inPieces
  have size := caps p inPieces a here
  constructor
  · rw [mul_div_assoc] at size
    linarith only [combined.2,selected.1,size.1]
  · linarith only [combined.1,selected.2,size.2]

/-- Dense incidence sets with the weak upper bounds admit one retained
subset with both factor-four caps. The loss is a constant independent
of the numbers of occupied coordinates. -/
theorem exists_factor_four_incidence_subset_of_weak_upper_caps (T : Finset (L × R))
    (positive : T.Nonempty) (weakL : ProjectionWeakUniform T Prod.fst 64)
    (weakR : ProjectionWeakUniform T Prod.snd 64)
    (largeL : 25600 ≤ (T.card:ℝ)/(T.image Prod.fst).card)
    (largeR : 25600 ≤ (T.card:ℝ)/(T.image Prod.snd).card) :
    ∃ kept ⊆ T, kept.Nonempty ∧ T.card ≤ 2^33*kept.card ∧
      (∀ a ∈ kept.image Prod.fst,
        ((kept.card:ℝ)/(kept.image Prod.fst).card)/4 ≤ projectionFiberCard kept Prod.fst a ∧
        (projectionFiberCard kept Prod.fst a:ℝ) ≤ 4*((kept.card:ℝ)/(kept.image Prod.fst).card)) ∧
      (∀ b ∈ kept.image Prod.snd,
        ((kept.card:ℝ)/(kept.image Prod.snd).card)/4 ≤ projectionFiberCard kept Prod.snd b ∧
        (projectionFiberCard kept Prod.snd b:ℝ) ≤ 4*((kept.card:ℝ)/(kept.image Prod.snd).card)) := by
  classical
  let A := T.image Prod.fst
  let B := T.image Prod.snd
  let refL := (T.card:ℝ)/A.card
  let refR := (T.card:ℝ)/B.card
  have aPos : (0:ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr (positive.image _))
  have bPos : (0:ℝ) < B.card := Nat.cast_pos.mpr (card_pos.mpr (positive.image _))
  have capL (a : L) : (projectionFiberCard T Prod.fst a:ℝ) ≤ 64*refL := by
    dsimp only [refL]
    rw [← mul_div_assoc]
    apply (le_div_iff₀ aPos).mpr
    exact_mod_cast (by simpa only [mul_comm] using weakL a)
  have capR (b : R) : (projectionFiberCard T Prod.snd b:ℝ) ≤ 64*refR := by
    dsimp only [refR]
    rw [← mul_div_assoc]
    apply (le_div_iff₀ bPos).mpr
    exact_mod_cast (by simpa only [mul_comm] using weakR b)
  obtain ⟨pieces,disjointL,disjointR,properties,budget⟩ :=
    exists_disjoint_relative_cap_pieces_in_residual T A B positive
    (fun e on => ⟨mem_image_of_mem _ on,mem_image_of_mem _ on⟩)
    largeL largeR capL capR T Subset.rfl
  have supported (p : RelativeCapPiece L R) (on : p ∈ pieces) {e : L × R} (edge : e ∈ p.kept) :
      e ∈ T ∧ e.1 ∈ p.left ∧ e.2 ∈ p.right := mem_incidenceRectangle.mp ((properties p on).2.1 edge)
  have leftPos (p : RelativeCapPiece L R) (on : p ∈ pieces) : 0 < p.left.card := by
    obtain ⟨e,edge⟩ := (properties p on).1
    exact card_pos.mpr ⟨e.1,(supported p on edge).2.1⟩
  have rightPos (p : RelativeCapPiece L R) (on : p ∈ pieces) : 0 < p.right.card := by
    obtain ⟨e,edge⟩ := (properties p on).1
    exact card_pos.mpr ⟨e.2,(supported p on edge).2.2⟩
  have edgeSub (p : RelativeCapPiece L R) (on : p ∈ pieces) : p.kept ⊆ T :=
    fun _ edge => (supported p on edge).1
  have scaleL : 0 < refL/512 := by change 25600 ≤ refL at largeL; linarith only [largeL]
  have scaleR : 0 < refR/512 := by change 25600 ≤ refR at largeR; linarith only [largeR]
  have binsL (p : RelativeCapPiece L R) (on : p ∈ pieces) : ∃ i : Fin 256,
      refL/512*(16/15:ℝ)^i.val ≤ (p.kept.card:ℝ)/p.left.card ∧
      (p.kept.card:ℝ)/p.left.card < refL/512*(16/15:ℝ)^(i.val+1) := by
    apply exists_average_bin scaleL (properties p on).2.2.2.2.1
    have upper : (p.kept.card:ℝ)/p.left.card ≤ 64*refL := by
      apply mean_le_of_fiber_upper p.kept Prod.fst (leftPos p on) (fun _ e => (supported p on e).2.1)
      intro a _
      exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (edgeSub p on)))).trans (capL a)
    exact upper.trans_eq (by ring)
  have binsR (p : RelativeCapPiece L R) (on : p ∈ pieces) : ∃ i : Fin 256,
      refR/512*(16/15:ℝ)^i.val ≤ (p.kept.card:ℝ)/p.right.card ∧
      (p.kept.card:ℝ)/p.right.card < refR/512*(16/15:ℝ)^(i.val+1) := by
    apply exists_average_bin scaleR (properties p on).2.2.2.2.2.1
    have upper : (p.kept.card:ℝ)/p.right.card ≤ 64*refR := by
      apply mean_le_of_fiber_upper p.kept Prod.snd (rightPos p on) (fun _ e => (supported p on e).2.2)
      intro b _
      exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (edgeSub p on)))).trans (capR b)
    exact upper.trans_eq (by ring)
  choose leftBin leftLow leftHigh using binsL
  choose rightBin rightLow rightHigh using binsR
  let key (p : RelativeCapPiece L R) := if h : p ∈ pieces then (leftBin p h,rightBin p h) else (0,0)
  obtain ⟨best,heavy⟩ := exists_heavy_average_bin pieces key (fun p => p.kept.card)
  let selected := pieces.filter (fun p => key p = best)
  have selectSub : selected ⊆ pieces := filter_subset _ _
  let joined := selected.biUnion RelativeCapPiece.kept
  have massDisjoint : (selected : Set (RelativeCapPiece L R)).PairwiseDisjoint RelativeCapPiece.kept := by
    intro p pOn q qOn apart
    refine disjoint_left.mpr ?_
    intro e pEdge qEdge
    have first := (supported p (selectSub pOn) pEdge).2.1
    have second := (supported q (selectSub qOn) qEdge).2.1
    exact (disjoint_left.mp (disjointL (selectSub pOn) (selectSub qOn) apart) first) second
  have keptMass : T.card ≤ 2^33*joined.card := calc
    _ ≤ 131072*(∑ p ∈ pieces, p.kept.card) := by omega
    _ ≤ 131072*(65536*(∑ p ∈ selected, p.kept.card)) :=
      Nat.mul_le_mul_left _ (by simpa only [Fintype.card_prod,Fintype.card_fin] using heavy)
    _ = _ := by
      rw [show joined.card = ∑ p ∈ selected, p.kept.card from card_biUnion massDisjoint,← Nat.mul_assoc]
      rfl
  have joinedSub : joined ⊆ T := fun _ e => by
    obtain ⟨p,on,edge⟩ := mem_biUnion.mp e
    exact edgeSub p (selectSub on) edge
  have joinedPresent : joined.Nonempty := by
    apply card_pos.mp
    have tPos := card_pos.mpr positive
    by_contra! zero
    rw [show joined.card = 0 by omega,Nat.mul_zero] at keptMass
    exact tPos.not_ge keptMass
  have leftFits (p : RelativeCapPiece L R) (on : p ∈ selected) :
      refL/512*(16/15:ℝ)^best.1.val ≤ (p.kept.card:ℝ)/p.left.card ∧
      (p.kept.card:ℝ)/p.left.card ≤ (16/15:ℝ)*(refL/512*(16/15:ℝ)^best.1.val) := by
    have base := selectSub on
    have e := (mem_filter.mp on).2
    have index : leftBin p base = best.1 := congrArg Prod.fst (by simpa only [key,dite_eq_left base] using e)
    refine ⟨index ▸ leftLow p base,?_⟩
    exact ((index ▸ leftHigh p base).le).trans_eq (by rw [pow_succ]; ring)
  have rightFits (p : RelativeCapPiece L R) (on : p ∈ selected) :
      refR/512*(16/15:ℝ)^best.2.val ≤ (p.kept.card:ℝ)/p.right.card ∧
      (p.kept.card:ℝ)/p.right.card ≤ (16/15:ℝ)*(refR/512*(16/15:ℝ)^best.2.val) := by
    have base := selectSub on
    have e := (mem_filter.mp on).2
    have index : rightBin p base = best.2 := congrArg Prod.snd (by simpa only [key,dite_eq_left base] using e)
    refine ⟨index ▸ rightLow p base,?_⟩
    exact ((index ▸ rightHigh p base).le).trans_eq (by rw [pow_succ]; ring)
  have leftImage : joined.image Prod.fst = selected.biUnion RelativeCapPiece.left := by
    rw [show joined = selected.biUnion RelativeCapPiece.kept from rfl,biUnion_image]
    apply biUnion_congr rfl
    intro p on
    apply Subset.antisymm
    · intro a member
      obtain ⟨e,edge,rfl⟩ := mem_image.mp member
      exact (supported p (selectSub on) edge).2.1
    · exact (properties p (selectSub on)).2.2.1
  have rightImage : joined.image Prod.snd = selected.biUnion RelativeCapPiece.right := by
    rw [show joined = selected.biUnion RelativeCapPiece.kept from rfl,biUnion_image]
    apply biUnion_congr rfl
    intro p on
    apply Subset.antisymm
    · intro b member
      obtain ⟨e,edge,rfl⟩ := mem_image.mp member
      exact (supported p (selectSub on) edge).2.2
    · exact (properties p (selectSub on)).2.2.2.1
  refine ⟨joined,joinedSub,joinedPresent,keptMass,?_,?_⟩
  · rw [leftImage]
    exact combine_caps_in_one_bin selected _ _ Prod.fst massDisjoint
      (fun _ pOn _ qOn apart => disjointL (selectSub pOn) (selectSub qOn) apart)
      (fun p on _ edge => (supported p (selectSub on) edge).2.1)
      (fun p on => leftPos p (selectSub on)) _ leftFits
      (fun p on => (properties p (selectSub on)).2.2.2.2.2.2.1)
  · rw [rightImage]
    exact combine_caps_in_one_bin selected _ _ Prod.snd massDisjoint
      (fun _ pOn _ qOn apart => disjointR (selectSub pOn) (selectSub qOn) apart)
      (fun p on _ edge => (supported p (selectSub on) edge).2.2)
      (fun p on => rightPos p (selectSub on)) _ rightFits
      (fun p on => (properties p (selectSub on)).2.2.2.2.2.2.2)
/-- A small mean after refinement bounds the original mass by the original support size. -/
theorem mass_le_of_small_restricted_mean {S T : Finset E} (f : E → U)
    (inside : T ⊆ S) (positive : T.Nonempty)
    (mass : S.card ≤ (4*(Nat.log 2 S.card+1)^2)*T.card)
    (small : (T.card:ℝ)/(T.image f).card < 25600) :
    S.card ≤ (102400*(Nat.log 2 S.card+1)^2)*(S.image f).card := by
  have pos : (0:ℝ) < (T.image f).card := Nat.cast_pos.mpr (card_pos.mpr (positive.image _))
  have tBound : T.card ≤ 25600*(T.image f).card := by
    exact_mod_cast ((div_lt_iff₀ pos).mp small).le
  calc
    _ ≤ (4*(Nat.log 2 S.card+1)^2)*T.card := mass
    _ ≤ (4*(Nat.log 2 S.card+1)^2)*(25600*(T.image f).card) := Nat.mul_le_mul_left _ tBound
    _ = (102400*(Nat.log 2 S.card+1)^2)*(T.image f).card := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card (image_mono f inside))

/-- With logarithmic-square loss, either one of the input supports
supplies a linear mass bound or a retained incidence set has the
factor-four caps relative to both of its own means. -/
theorem factor_four_incidence_subset_or_low_mean (S : Finset (L × R))
    (positive : S.Nonempty) :
    let width := (Nat.log 2 S.card+1)^2
    S.card ≤ (102400*width)*(S.image Prod.fst).card ∨
    S.card ≤ (102400*width)*(S.image Prod.snd).card ∨
    ∃ kept ⊆ S, kept.Nonempty ∧ S.card ≤ (2^35*width)*kept.card ∧
      (∀ a ∈ kept.image Prod.fst,
        ((kept.card:ℝ)/(kept.image Prod.fst).card)/4 ≤ projectionFiberCard kept Prod.fst a ∧
        (projectionFiberCard kept Prod.fst a:ℝ) ≤ 4*((kept.card:ℝ)/(kept.image Prod.fst).card)) ∧
      (∀ b ∈ kept.image Prod.snd,
        ((kept.card:ℝ)/(kept.image Prod.snd).card)/4 ≤ projectionFiberCard kept Prod.snd b ∧
        (projectionFiberCard kept Prod.snd b:ℝ) ≤ 4*((kept.card:ℝ)/(kept.image Prod.snd).card)) := by
  obtain ⟨T,sub,retained,weakL,weakR⟩ := exists_two_projection_weak_uniform_subset S positive Prod.fst Prod.snd
  have present : T.Nonempty := by
    by_contra! empty
    simp [empty] at retained
    exact positive.ne_empty retained
  by_cases largeL : 25600 ≤ (T.card:ℝ)/(T.image Prod.fst).card
  · by_cases largeR : 25600 ≤ (T.card:ℝ)/(T.image Prod.snd).card
    · obtain ⟨kept,inside,nonempty,mass,leftCaps,rightCaps⟩ :=
        exists_factor_four_incidence_subset_of_weak_upper_caps T present weakL weakR largeL largeR
      refine Or.inr (Or.inr ⟨kept,inside.trans sub,nonempty,?_,leftCaps,rightCaps⟩)
      exact retained.trans ((Nat.mul_le_mul_left _ mass).trans_eq (by ring))
    · exact Or.inr (Or.inl (mass_le_of_small_restricted_mean Prod.snd sub present retained (lt_of_not_ge largeR)))
  · exact Or.inl (mass_le_of_small_restricted_mean Prod.fst sub present retained (lt_of_not_ge largeL))

end OnlineReachabilityPreservers
