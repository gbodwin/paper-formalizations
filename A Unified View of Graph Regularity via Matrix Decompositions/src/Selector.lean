import Profiles
open Finset
namespace GraphRegularity.OneSide
open Search
variable {n k : ℕ}

theorem row_sum (A : Fin n × Fin n → ℚ) (s t : Mask n) :
    num A (s,t) = val (rowx A t) s := by
  rw [num,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  cases h : s i <;> simp [inside,h,rowx]

theorem col_sum (A : Fin n × Fin n → ℚ) (s t : Mask n) :
    num A (s,t) = val (colx A s) t := by
  rw [num,Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro j _
  cases h : t j <;> simp [inside,h,colx]

theorem row_key (A : Fin n × Fin n → ℚ) (d : Fin n → ℚ) (s t : Mask n) :
    key (num A) d (s,t) = merit (val (rowx A t) s) (val d s) / val d t := by
  rw [key,row_sum,merit,div_div]
  rfl

theorem col_key (A : Fin n × Fin n → ℚ) (d : Fin n → ℚ) (s t : Mask n) :
    key (num A) d (s,t) = merit (val (colx A s) t) (val d t) / val d s := by
  rw [key,col_sum,merit,div_div,mul_comm (val d t)]
  rfl

theorem dominates {A : Fin n × Fin n → ℚ} {d : Fin n → ℚ} {g : Fin n → Fin k}
    (hd : ∀ i, 0 ≤ d i) (hg : Groups A d g) (C : Pair n) (hC : 0 < den d C) :
    ∃ B ∈ candidates A d g, 0 < den d B ∧ key (num A) d C ≤ key (num A) d B := by
  obtain ⟨s,t⟩ := C
  change 0 < val d s * val d t at hC
  have hs := pos_of_mul_pos_left hC (cost_nn hd t)
  have ht := pos_of_mul_pos_right hC (cost_nn hd s)
  obtain ⟨i,u,hu,hp,hr⟩ := improve (rowx A t) d hd s hs
  let p := anchor i u
  obtain ⟨j,v,hv,hq,hc⟩ := improve (colx A p) d hd t ht
  let q := anchor j v
  have hm : v ∈ levels (colx A p) d := by
    rcases hv with rfl|⟨b,hb,rfl⟩
    · exact List.mem_cons_self
    exact rounded _ _ hd b hb
  refine ⟨(p,q),List.mem_flatMap.mpr ⟨p,grouped hg t u hu i,
    List.mem_map.mpr ⟨q,anchor_mem j hm,rfl⟩⟩,mul_pos hp hq,?_⟩
  apply le_trans (b := key (num A) d (p,t))
  · rw [row_key,row_key]
    exact div_le_div_of_nonneg_right hr ht.le
  rw [col_key,col_key]
  exact div_le_div_of_nonneg_right hc hp.le

def selectPair (A : Fin n × Fin n → ℚ) (d : Fin n → ℚ) (g : Fin n → Fin k) : Pair n :=
  scan (num A) d (fun _ => true,fun _ => true) (candidates A d g)

theorem exact_profiles {A : Fin n × Fin n → ℚ} {d : Fin n → ℚ} {g : Fin n → Fin k}
    (hd : ∀ i, 0 ≤ d i) (h : 0 < ∑ i, d i) (hg : Groups A d g) :
    0 < den d (selectPair A d g) ∧
    ∀ C, 0 < den d C → ratio (num A) d C ≤ ratio (num A) d (selectPair A d g) := by
  have hi : 0 < den d (fun _ => true,fun _ => true) := by
    simpa [den] using mul_pos h h
  have hs := scan_spec (num A) d _ hi (candidates A d g)
  refine ⟨hs.1,fun C hC => ?_⟩
  obtain ⟨B,hm,hb,hk'⟩ := dominates hd hg C hC
  have hk : (key (num A) d C : ℝ) ≤ key (num A) d (selectPair A d g) :=
    Rat.cast_le.mpr (hk'.trans (hs.2 B hm hb))
  rw [key_eq _ d C hC,key_eq _ d (selectPair A d g) hs.1] at hk
  generalize ratio (num A) d C = x, ratio (num A) d (selectPair A d g) = y at hk ⊢
  by_contra! hn
  rcases le_total 0 y with hy|hy
  · rw [abs_of_pos (hy.trans_lt hn),abs_of_nonneg hy] at hk
    nlinarith
  · rw [abs_of_nonpos hy] at hk
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx] at hk
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn.ne)]
    · rw [abs_of_nonpos hx] at hk
      nlinarith

theorem unrestricted (A : Fin n × Fin n → ℚ) {d : Fin n → ℚ}
    (hd : ∀ i, 0 ≤ d i) (h : 0 < ∑ i, d i) :
    0 < den d (selectPair A d id) ∧
    ∀ C, 0 < den d C → ratio (num A) d C ≤ ratio (num A) d (selectPair A d id) := by
  apply exact_profiles hd h
  intro i j hij
  change i = j at hij
  subst j
  exact ⟨1,zero_lt_one,by simp,by simp⟩

end GraphRegularity.OneSide
