import OnlineReachabilityPreservers.HalfSixPairedScores
import OnlineReachabilityPreservers.HalfSixSquareGrid

/-! Choose a shared width for one of the two contributions. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
variable {n p L M : ℕ} {rows : Fin p → List (Fin n)} {i : Fin p}

noncomputable def gridCommon (rows : Fin p → List (Fin n)) (L : ℕ) (i : Fin p) :=
  (compatibleRowEndpoints rows i (gridWidth L (rows i).length)).card

noncomputable def gridMissed (rows : Fin p → List (Fin n)) (L : ℕ) (i : Fin p) :=
  (missedScorePositions rows i (gridWidth L (rows i).length)).card

theorem grid_common_pack (ss : (rows i).Nodup) (pos : 0<L) :
    ChargedRowPack rows i (gridWidth L (rows i).length) (gridCommon rows L i)
      (4*((rows i).length+L)) := by
  let d := (rows i).length
  let W := gridWidth L d
  obtain ⟨lo,hi,_⟩ := gridWidth_bounds (d := d) pos
  have pw : 0<W := pos.trans_le lo
  obtain ⟨q,bound,pieces,sub,disj,width,mass,arc,river⟩ :=
    halfSixRowPacking_of_compatible_endpoints (r := 1) (target := gridCommon rows L i) ss pw
      (by rw [one_mul]; exact le_rfl)
  refine ⟨q,?_,pieces,sub,disj,width,mass.trans (Nat.mul_le_mul_right _ (by decide)),arc,river⟩
  have h := Nat.mul_le_mul_right W bound
  rw [mul_assoc,add_mul,one_mul] at h
  have cap := Nat.div_mul_le_self (rows i).length W
  change W ≤ (rows i).length+2*L at hi
  change q*W ≤ _
  omega

theorem grid_missed_pack (ss : (rows i).Nodup) (pos : 0<L) :
    ∃ m, gridMissed rows L i ≤ 3*m ∧ ChargedRowPack rows i L m (2*((rows i).length+L)) := by
  obtain ⟨q,bound,pieces,sub,disj,width,mass,arc,river⟩ :=
    paired_score_pack ss pos (gridWidth_bounds (d := (rows i).length) pos).2.2
  refine ⟨50*∑ j, (pieces j).length, mass.trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)),
    q,?_,pieces,sub,disj,width,le_rfl,arc,river⟩
  have h := Nat.mul_le_mul_right L bound
  rw [mul_assoc,add_mul,one_mul] at h
  have cap := Nat.div_mul_le_self (rows i).length L
  omega

theorem grid_charged_selection (ss : ∀ i, (rows i).Nodup)
    (hp : 0<p) (long : p≤M) (upper : (∑ i, (rows i).length) ≤ M)
    (cover : M ≤ 20*((∑ i, gridCommon rows (M/p) i) + ∑ i, gridMissed rows (M/p) i)) :
    ∃ W ≥ M/p, ∃ m c : Fin p → ℕ,
      M ≤ 320*(gridLevel (M/p) n + 1)*(∑ i, m i) ∧ (∑ i, c i) ≤ 640*(∑ i, m i) ∧
      ∀ i, ChargedRowPack rows i W (m i) (c i) := by
  let L := M/p
  let t := gridLevel L n + 1
  have ht : 0<t := Nat.succ_pos _
  have pos : 0<L := Nat.div_pos long hp
  have budget : p*L ≤ M := Nat.mul_div_le M p
  by_cases fine : M ≤ 40*∑ i, gridMissed rows L i
  · choose m pay pack using fun i => grid_missed_pack (ss i) pos
    have h := sum_le_sum (s := univ) fun i _ => pay i
    rw [← mul_sum] at h
    refine ⟨L,le_rfl,m,fun i => 2*((rows i).length+L),?_,?_,pack⟩
    · exact (show M ≤ 120*∑ i, m i by omega).trans
        (Nat.mul_le_mul_right _ (show 120 ≤ 320*t by omega))
    rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    omega
  let u (i : Fin p) : Fin t ⊕ Fin t := .inl ⟨gridLevel L (rows i).length,by
    have len : (rows i).length ≤ n := by
      rw [← List.toFinset_card_of_nodup (ss i)]
      simpa using card_le_univ (rows i).toFinset
    exact Nat.lt_succ_of_le (Nat.log_mono_right (Nat.log_mono_right (Nat.div_le_div_right len)))⟩
  let C := gridCommon rows L
  let D (i : Fin p) := 4*((rows i).length+L)
  have room : (∑ i, D i) ≤ 8*M := by
    unfold D
    rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    omega
  have enough : M ≤ 40*∑ i, C i := by
    change M ≤ 20*((∑ i, C i) + ∑ i, gridMissed rows L i) at cover
    omega
  obtain ⟨j,large,fit⟩ := charged_choice u C D ht (hp.trans_le long) enough room
  let w (a : Fin t ⊕ Fin t) := L*2^(2^(a.elim Fin.val Fin.val))
  refine ⟨w j,Nat.le_mul_of_pos_right _ (by positivity),fun i => if u i = j then C i else 0,
    fun i => if u i = j then D i else 0,large,fit,?_⟩
  intro i
  by_cases e : u i = j
  · subst j
    simp only [↓reduceIte]
    exact grid_common_pack (ss i) pos
  simp only [e,↓reduceIte]
  exact ChargedRowPack.empty ..

end OnlineReachabilityPreservers
