import PolynomialVFT.Faster
noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

variable [Fintype V] {f b : ℕ} [NeZero f]


def logs (V : Type) [Fintype V] := 16*depth V
def rounds (V : Type) [Fintype V] (f : ℕ) := f * logs V
theorem enough (V : Type) [Fintype V] (f : ℕ) [NeZero f] :
    depth V*(f+8)+2 ≤ rounds V f := by
  have hf := NeZero.pos f
  have hd : 1 ≤ depth V := by unfold depth; omega
  unfold rounds logs
  nlinarith

theorem valid_tail (G : SimpleGraph V) (hn : f ≤ Fintype.card V) :
    WHP (Fintype.card V^6) (valid (b := rounds V f) (f := f) G) := by
  let D := G.edgeFinset ×ˢ (univ : Finset (Fin f → Option V))
  let P := fun j : Sym2 V × (Fin f → Option V) => fun x : Batch V f (rounds V f) =>
    (decode j.2).card ≤ f ∧ Disjoint (decode j.2) j.1.toFinset ∧ ¬success j.1 (decode j.2) x
  have hN : Fintype.card V + 1 ≤ 2^depth V := Nat.lt_pow_succ_log_self (by decide) _
  have ht : Fintype.card V^6 * D.card ≤ 2^(rounds V f-2) := by
    have he := enough V f
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (show depth V*(f+8) ≤ rounds V f-2 by omega))
    unfold D
    rw [card_product,card_univ,Fintype.card_fun,Fintype.card_option,Fintype.card_fin,
      pow_mul,pow_add]
    apply le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_of_succ_le hN) 6)
      (Nat.mul_le_mul ((edges G).trans (Nat.pow_le_pow_left (Nat.le_of_succ_le hN) _))
        (Nat.pow_le_pow_left hN _)))
    exact le_of_eq (by ring)
  refine le_trans (Nat.mul_le_mul_left _ (count_mono ?_))
    (union_bound D P _ _ (by positivity) ht ?_)
  · intro x hx
    by_contra hh
    apply hx
    intro e he F hF hd
    obtain ⟨z,rfl⟩ := encode_faults F hF
    exact of_not_not (fun h => hh ⟨(e,z),mem_product.mpr
      ⟨mem_edgeFinset.mpr he,mem_univ _⟩,hF,hd,h⟩)
  · rintro ⟨e,z⟩ hj
    have he := G.not_isDiag_of_mem_edgeFinset (mem_product.mp hj).1
    by_cases hi : (decode z).card ≤ f ∧ Disjoint (decode z) e.toFinset
    · have hs := enough V f
      have heq : rounds V f = (rounds V f-2)+2 := by omega
      unfold P
      rw [heq,Nat.add_sub_cancel]
      exact le_trans (Nat.mul_le_mul_left _ (count_mono (fun _ h => h.2.2)))
        (per_pair e he (decode z) hi.1 hi.2 hn _)
    have hz : count (P (e,z)) = 0 := by
      rw [count_def,card_eq_zero,eq_empty_iff_forall_notMem]
      exact fun _ h => hi ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).2.2.1⟩
    simp [hz]


theorem joint_prob (S : Finset V) :
    (2*f)^S.card * count (fun r : Draw V f => S ⊆ sample r) =
      Fintype.card (Draw V f) := by
  induction S using Finset.induction_on with
  | empty => simp [count]
  | @insert v S h ih =>
    have hp := add_point (f := f) v (fun U => S ⊆ U)
    have hh (r : Draw V f) : S ⊆ insert v (sample r) ↔ S ⊆ sample r := by
      exact ⟨fun hg x hx => (mem_insert.mp (hg hx)).resolve_left
        (fun he => h (he ▸ hx)),fun hg => hg.trans (subset_insert _ _)⟩
    simp only [hh] at hp
    simp only [card_insert_of_notMem h,pow_succ,mul_assoc,insert_subset_iff]
    rw [← mul_assoc 2 f,hp,ih]

def loads (x : Batch V f (rounds V f)) :=
  ∀ S : Finset V, 1 ≤ S.card → S.card ≤ 3 →
    trials (fun r => S ⊆ sample r) x ≤ 32768*f^(3-S.card)*logs V

theorem load_tail (S : Finset V) (h1 : 1 ≤ S.card) (h3 : S.card ≤ 3) :
    2^(logs V) * count (fun x : Batch V f (rounds V f) =>
      32768*f^(3-S.card)*logs V < trials (fun r => S ⊆ sample r) x) ≤
      Fintype.card (Batch V f (rounds V f)) := by
  let n := f^S.card
  let d := 8192*f^(3-S.card)*logs V
  have hf := NeZero.pos f
  have heq : amount f (rounds V f) = n*d := by
    have hh : f^S.card * f^(3-S.card) = f^3 := by rw [← pow_add,Nat.add_sub_of_le h3]
    unfold amount rounds n d
    rw [show f^S.card * (8192*f^(3-S.card)*logs V) =
      8192*(f^S.card*f^(3-S.card))*logs V by ring,hh]
    ring
  have hp : 2*n * count (fun r : Draw V f => S ⊆ sample r) ≤ Fintype.card (Draw V f) := by
    apply le_trans _ (joint_prob (f := f) S).le
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) h1))
  have hd : logs V ≤ d := Nat.le_mul_of_pos_left _ (by positivity)
  refine le_trans (Nat.mul_le_mul_left _ (count_mono ?_)) (reuse_upper _ n d _ _ heq hp hd)
  intro x hx
  unfold d
  exact lt_of_le_of_lt (by nlinarith only [Nat.zero_le (f^(3-S.card)*logs V)]) hx

theorem loads_whp (f : ℕ) [NeZero f] :
    WHP (Fintype.card V^6) (loads (V := V) (f := f)) := by
  let D := (univ : Finset (Fin 3 → Option V))
  let P := fun z (x : Batch V f (rounds V f)) =>
    1 ≤ (decode (f := 3) z).card ∧ (decode z).card ≤ 3 ∧
      32768*f^(3-(decode z).card)*logs V < trials (fun r => decode z ⊆ sample r) x
  have hN : Fintype.card V + 1 ≤ 2^depth V := Nat.lt_pow_succ_log_self (by decide) _
  have ht : Fintype.card V^6 * D.card ≤ 2^logs V := by
    unfold D logs
    rw [card_univ,Fintype.card_fun,Fintype.card_option,Fintype.card_fin]
    apply le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_of_succ_le hN) 6)
      (Nat.pow_le_pow_left hN _))
    rw [← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine le_trans (Nat.mul_le_mul_left _ (count_mono ?_))
    (union_bound D P _ _ (by positivity) ht ?_)
  · intro x hx
    by_contra hh
    apply hx
    intro S h1 h3
    obtain ⟨z,rfl⟩ := encode_faults S h3
    exact le_of_not_gt fun h => hh ⟨z,mem_univ _,h1,h3,h⟩
  · intro z _
    by_cases hi : 1 ≤ (decode z).card ∧ (decode z).card ≤ 3
    · exact le_trans (Nat.mul_le_mul_left _ (count_mono (fun _ h => h.2.2)))
        (load_tail _ hi.1 hi.2)
    have hz : count (P z) = 0 := by
      rw [count_def,card_eq_zero,eq_empty_iff_forall_notMem]
      exact fun _ h => hi ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).2.2.1⟩
    simp [hz]
end PolynomialVFT
