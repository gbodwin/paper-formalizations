import OnlineReachabilityPreservers.HalfSixCapacityTrim
import OnlineReachabilityPreservers.FullLengthBucketCleaning

/-! Shorten one length class to a common length before applying the
full-bridge vertex cleaning theorem. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Fork
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p k W : ℕ}

theorem uniform (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) k) (pos : 0 < ∑ i, (rows i).length)
    (cap : ∀ i, (rows i).length ≤ W) :
    let M := ∑ i, (rows i).length
    ∃ q ≤ p, ∃ out : Fin q → List (Fin n), ∃ L,
      (∀ i, (out i).Nodup) ∧ BridgeFree (Before out) k ∧ (∀ i, (out i).length = L) ∧
      M ≤ (16*(Nat.log 2 (2*p*W/M)+1))*(∑ i, (out i).length) ∧ (∑ i, (out i).length) ≤ M := by
  intro M
  obtain ⟨kept,sub,gain,bound⟩ := exists_capped_row_scale rows cap pos
  let A := univ.filter fun i => kept i ≠ []
  let f (i : A) := (kept i.val).length
  have eq : (∑ i : A, f i) = ∑ i, (kept i).length := by
    rw [show (∑ i : A, f i) = ∑ i ∈ A, (kept i).length from A.sum_coe_sort (fun i => (kept i).length)]
    unfold A
    rw [sum_filter]
    exact sum_congr rfl fun i _ => by by_cases e : kept i = [] <;> simp [e]
  have positive : 0 < ∑ i : A, f i := by
    rw [eq]
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,mul_zero] at gain
    omega
  obtain ⟨j,_,big⟩ := exists_max_image univ f (nonempty_of_sum_ne_zero (ne_of_gt positive))
  have high (i : A) := big i (mem_univ _)
  have supply : (∑ i : A, f i) ≤ p*f j := by
    apply (sum_le_sum (s := univ) (g := fun _ => f j) big).trans
    rw [sum_const,card_univ,Fintype.card_coe,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by simpa using card_le_univ A)
  have room : Fintype.card A * f j ≤ 2*∑ i : A, f i := by
    rw [Fintype.card_coe,eq]
    exact bound j
  obtain ⟨q,fit,e,L,_,lower,cost⟩ := capacity_sample (p := p) f
    (Nat.pos_of_mul_pos_left (positive.trans_le supply)) (by decide : 0<2)
    room high (by omega)
  let out (i : Fin q) := (kept (e i).val).take L
  have inside (i) : (out i).Sublist (rows (e i).val) := (List.take_sublist ..).trans (sub _)
  have len (i) : (out i).length = L := by
    have lo : L ≤ (kept (e i).val).length := lower i
    simp only [out,List.length_take,min_eq_left lo]
  refine ⟨q,fit,out,L,fun i => (inside i).nodup (ss _),?_,len,?_,?_⟩
  · intro d small
    exact ⟨fun b => (free small).false (b.mapPaths (fun i => (e i).val)
      (Subtype.val_injective.comp e.injective) fun i _ _ step =>
        listBefore_of_sublist (paths := fun i => rows (e i).val) (ss _) (inside i) step)⟩
  · rw [eq] at cost
    simp only [len,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact (gain.trans (Nat.mul_le_mul_left _ cost)).trans_eq (by ring)
  apply (sum_le_sum fun i _ => (inside i).length_le).trans
  let g := fun i => (e i).val
  have inj : Function.Injective g := Subtype.val_injective.comp e.injective
  have ub := sum_le_sum_of_subset (f := fun j => (rows j).length) (subset_univ (univ.image g))
  rw [sum_image inj.injOn] at ub
  exact ub

end OnlineReachabilityPreservers.Detour.Fork
