import Anchored

open Finset
namespace GraphRegularity.PositiveSelector
open Layers Appendix
variable {n : ℕ}

def W (d : V n → ℕ) := ∑ i, d i
def requests (d : V n → ℕ) : List (Guess n) :=
  let nums := List.range' 1 (W d)
  let ids := List.finRange n
  ((nums ×ˢ nums) ×ˢ (ids ×ˢ ids)).map fun p => ⟨p.1.1,p.1.2,p.2.1,p.2.2⟩

theorem calls (d : V n → ℕ) : (requests d).length = (W d)^2*n^2 := by
  simp [requests,List.length_product,pow_two]

def rawLevels (Q : Point n) :=
  ((List.finRange n).map Q.x ++ (List.finRange n).map Q.y)
def cuts (Q : Point n) : List (Pair n) :=
  ((rawLevels Q).dedup.filter fun t => decide (0 < t)).map fun t =>
    (fun i => decide (t ≤ Q.x i),fun j => decide (t ≤ Q.y j))

def branch (solve : Solver n) (A : QMat n) (d : V n → ℕ) (g : Guess n) :=
  match solve A d g with
  | none => []
  | some Q => cuts Q

def pool (solve : Solver n) (A : QMat n) (d : V n → ℕ) :=
  (requests d).flatMap (branch solve A d)

theorem count (solve : Solver n) (A : QMat n) (d : V n → ℕ) :
    (pool solve A d).length ≤ 2*n*((W d)^2*n^2) := by
  rw [← calls]
  unfold pool
  induction requests d with
  | nil => simp
  | cons g l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,mul_add,mul_one,add_comm _ (2*n)]
    apply Nat.add_le_add _ ih
    unfold branch
    split
    · simp
    · rename_i Q _
      rw [cuts,List.length_map]
      apply (List.length_filter_le _ _).trans
      apply (List.dedup_sublist _).length_le.trans
      simp [rawLevels,two_mul]

theorem level_mem (Q : Point n) {t : ℝ} (ht : t ∈ levels (liftQ Q.x) (liftQ Q.y)) :
    (threshold (liftQ Q.x) t, threshold (liftQ Q.y) t) ∈ cuts Q := by
  have e : ∃ u ∈ rawLevels Q, (u:ℝ) = t := by
    rcases mem_union.mp (mem_filter.mp ht).1 with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact ⟨Q.x i,List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩),rfl⟩
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact ⟨Q.y i,List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩),rfl⟩
  obtain ⟨u,hu,rfl⟩ := e
  have hp : (0:ℝ) < u := (mem_filter.mp ht).2
  refine List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨List.mem_dedup.mpr hu,
    decide_eq_true (by exact_mod_cast hp)⟩,?_⟩
  apply Prod.ext <;> funext k <;> simp [Layers.threshold,liftQ]

theorem vol_bound (d : V n → ℕ) (S : V n → Bool) : volN d S ≤ W d := by
  apply sum_le_sum
  intro i _
  split <;> simp

theorem anchor {d : V n → ℕ} {S : V n → Bool} (h : 0 < volN d S) :
    ∃ i, S i ∧ 0 < d i := by
  unfold volN at h
  obtain ⟨i,_,hi⟩ := (sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h
  refine ⟨i,?_⟩
  cases hh : S i <;> simp_all

def costsQ (d : V n → ℕ) := fun i => (d i : ℚ)

theorem den_eq (d : V n → ℕ) (C : Pair n) :
    Search.den (costsQ d) C = (volN d C.1:ℚ) * volN d C.2 := by
  simp [Search.den,costsQ,volN]

theorem valid (d : V n → ℕ) (C : Pair n) :
    0 < Search.den (costsQ d) C ↔ 0 < volN d C.1 ∧ 0 < volN d C.2 := by
  rw [den_eq,← Nat.cast_mul,Nat.cast_pos]
  exact ⟨fun h => ⟨Nat.pos_of_mul_pos_right h, Nat.pos_of_mul_pos_left h⟩,fun h => Nat.mul_pos h.1 h.2⟩

theorem score_eq (A : QMat n) (d : V n → ℕ) (C : Pair n) :
    Search.ratio (Search.num A) (costsQ d) C = ratio (matrix A) (costs d) C := by
  simp [Search.ratio,ratio,rect_eq,vol_eq,den_eq]

theorem covers {solve : Solver n} {A : QMat n} {d : V n → ℕ}
    (ha : ∀ p, 0 ≤ A p) (hs : solvesLP solve A d) (C : Pair n)
    (hu : 0 < volN d C.1) (hv : 0 < volN d C.2) :
    ∃ D ∈ pool solve A d, 0 < Search.den (costsQ d) D ∧
      ratio (matrix A) (costs d) C ≤ ratio (matrix A) (costs d) D := by
  obtain ⟨i,hi,pi⟩ := anchor hu
  obtain ⟨j,hj,pj⟩ := anchor hv
  let g : Guess n := ⟨volN d C.1,volN d C.2,i,j⟩
  have gm : g ∈ requests d := by
    have inrange (k : ℕ) (hk : 0 < k) (h : k ≤ W d) : k ∈ List.range' 1 (W d) :=
      List.mem_range'.mpr ⟨k-1,by omega,by omega⟩
    exact List.mem_map.mpr ⟨((volN d C.1,volN d C.2),(i,j)),List.mem_product.mpr
      ⟨List.mem_product.mpr ⟨inrange _ hu (vol_bound _ _),inrange _ hv (vol_bound _ _)⟩,
       List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩⟩,rfl⟩
  obtain ⟨Q,eq,hq,hm⟩ := hs g _ (witness_ok d C hi hj)
  rw [witness_value] at hm
  obtain ⟨t,ht,hl,hr,hge⟩ := roundLP (C := C) ha hq pi pj rfl rfl hu hv hm
  refine ⟨_,List.mem_flatMap.mpr ⟨g,gm,?_⟩,(valid _ _).mpr ⟨hl,hr⟩,hge⟩
  rw [branch,eq]
  exact level_mem Q ht

def winner (solve : Solver n) (A : QMat n) (d : V n → ℕ) :=
  Search.scan (Search.num A) (costsQ d)
    (fun _ => true,fun _ => true) (pool solve A d)

def select (solve : Solver n) (A : QMat n) (d : V n → ℕ) :=
  if W d = 0 then none else some (winner solve A d)

theorem zero_total (solve : Solver n) (A : QMat n) (d : V n → ℕ) (hw : W d = 0) :
    select solve A d = none ∧ ∀ S, volN d S = 0 := by
  exact ⟨ite_eq_left hw,fun S => Nat.eq_zero_of_le_zero ((vol_bound d S).trans_eq hw)⟩

theorem theorem19 {solve : Solver n} {A : QMat n} {d : V n → ℕ}
    (ha : ∀ p, 0 ≤ A p) (hs : solvesLP solve A d) (hw : 0 < W d) :
    ∃ D, select solve A d = some D ∧ 0 < volN d D.1 ∧ 0 < volN d D.2 ∧
      ∀ C : Pair n, 0 < volN d C.1 → 0 < volN d C.2 →
        ratio (matrix A) (costs d) C ≤ ratio (matrix A) (costs d) D := by
  let D := winner solve A d
  let all : Pair n := (fun _ => true,fun _ => true)
  have init : 0 < Search.den (costsQ d) all :=
    (valid d all).mpr (by simpa [all,volN,W] using hw)
  have best := Search.scan_spec (Search.num A) (costsQ d) all init (pool solve A d)
  have pos := (valid d D).mp best.1
  refine ⟨D,ite_eq_right hw.ne',pos.1,pos.2,?_⟩
  intro C hu hv
  obtain ⟨E,he,ep,lt⟩ := covers ha hs C hu hv
  apply lt.trans
  have h : (Search.key (Search.num A) (costsQ d) E:ℝ) ≤
      (Search.key (Search.num A) (costsQ d) D:ℝ) := Rat.cast_le.mpr (best.2 E he ep)
  have nn (X : Pair n) : 0 ≤ ratio (matrix A) (costs d) X := by
    apply div_nonneg _ (Real.sqrt_nonneg _)
    apply sum_nonneg
    intro p _
    split
    · exact Rat.cast_nonneg.mpr (ha p)
    · exact le_rfl
  rw [Search.key_eq _ _ E ep,Search.key_eq _ _ D best.1,score_eq,score_eq,
    abs_of_nonneg (nn E),abs_of_nonneg (nn D)] at h
  exact le_of_sq_le_sq (by simpa only [sq] using h) (nn D)

end GraphRegularity.PositiveSelector
