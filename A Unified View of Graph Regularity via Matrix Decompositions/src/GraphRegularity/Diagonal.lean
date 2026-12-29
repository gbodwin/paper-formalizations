import GraphRegularity.Threshold
import Mathlib.Analysis.InnerProductSpace.Spectrum
noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace GraphRegularity
variable {V : Type} [Fintype V]

def gramMap (x : Vec (V × V)) : Vec V →ₗ[ℝ] Vec V where
  toFun z := ∑ j, ⟪col x j,z⟫ • col x j
  map_add' a b := by simp [inner_add_right,add_smul,sum_add_distrib]
  map_smul' a b := by simp [inner_smul_right,mul_smul,smul_sum]

theorem gram_self (x : Vec (V × V)) (a b : Vec V) :
    ⟪gramMap x a,b⟫ = ∑ j, ⟪col x j,a⟫ * ⟪col x j,b⟫ := by
  simp [gramMap,sum_inner,real_inner_smul_left]

theorem gram_symmetric (x : Vec (V × V)) : (gramMap x).IsSymmetric := by
  intro a b
  rw [real_inner_comm (gramMap x b) a,gram_self,gram_self]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem gram_exists (x : Vec (V × V)) :
    ∃ (u : OrthonormalBasis (Fin (Fintype.card V)) ℝ (Vec V)) (σ : Fin (Fintype.card V) → ℝ),
    GramSpectrum x u σ ∧ (∀ i, 0 ≤ σ i) ∧ Antitone σ ∧
      ∀ i, gramMap x (u i) = (σ i ^ 2) • u i := by
  have hn : Module.finrank ℝ (Vec V) = Fintype.card V := by simp [Vec]
  have h := gram_symmetric x
  let u := h.eigenvectorBasis hn
  let s := h.eigenvalues hn
  have he (i) : gramMap x (u i) = s i • u i := by
    simp [s,u]
  have hp (i) : 0 ≤ s i := by
    have hh := gram_self x (u i) (u i)
    rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq,u.orthonormal.1,one_pow,mul_one] at hh
    rw [hh]
    exact sum_nonneg fun _ _ => mul_self_nonneg _
  refine ⟨u,fun i => Real.sqrt (s i),?_,fun i => Real.sqrt_nonneg _,
    fun _ _ hij => Real.sqrt_le_sqrt (h.eigenvalues_antitone hn hij),fun i => ?_⟩
  · intro z
    calc
      _ = ⟪gramMap x z,z⟫ := by rw [gram_self]; simp [sq]
      _ = ⟪gramMap x (∑ i, ⟪u i,z⟫ • u i),z⟫ := by rw [u.sum_repr' z]
      _ = _ := by
        rw [map_sum,sum_inner]
        apply sum_congr rfl
        intro i _
        rw [map_smul,he,real_inner_smul_left,real_inner_smul_left,Real.sq_sqrt (hp i)]
        ring
  · rw [Real.sq_sqrt (hp i),he]


theorem lemma9_full (A : Mat V) {d : V → ℝ} (hd : ∀ i, 0 < d i) :
    let x := input A d
    ∃ (u : OrthonormalBasis (Fin (Fintype.card V)) ℝ (Vec V)) (σ : Fin (Fintype.card V) → ℝ),
      GramSpectrum x u σ ∧ (∀ i, 0 ≤ σ i) ∧ Antitone σ ∧
      (∀ i, gramMap x (u i) = (σ i ^ 2) • u i) ∧
      ∀ r : ℕ, (∑ i ∈ range r, phi x (atom d) i ^ 2) ≤
        ∑ i ∈ univ.filter (fun i : Fin (Fintype.card V) => i.val < r), σ i ^ 2 := by
  intro x
  obtain ⟨u,σ,h,hp,ha,he⟩ := gram_exists x
  refine ⟨u,σ,h,hp,ha,he,fun r => ?_⟩
  let S := univ.filter (fun i : Fin (Fintype.card V) => i.val < r)
  by_cases hr : r < Fintype.card V
  · let j : Fin (Fintype.card V) := ⟨r,hr⟩
    have hc : r ≤ S.card := by
      let e : Fin r ↪ Fin (Fintype.card V) := Fin.castLEEmb hr.le
      have hs : univ.map e ⊆ S := by
        intro i hi
        obtain ⟨a,_,rfl⟩ := mem_map.mp hi
        exact mem_filter.mpr ⟨mem_univ _,a.isLt⟩
      simpa using card_le_card hs
    refine lemma9 A hd r h S (σ j ^ 2) (sq_nonneg _) (.inl hc) ?_ ?_
    · intro i hi
      exact pow_le_pow_left₀ (hp _) (ha (show i ≤ j from (mem_filter.mp hi).2.le)) 2
    · intro i hi
      have hu : j ≤ i := Nat.le_of_not_lt (fun hlt => hi (mem_filter.mpr ⟨mem_univ _,hlt⟩))
      exact pow_le_pow_left₀ (hp _) (ha hu) 2
  · refine lemma9 A hd r h S 0 le_rfl (.inr rfl) (fun _ _ => sq_nonneg _) ?_
    intro i hi
    exact (hi (mem_filter.mpr ⟨mem_univ _,i.isLt.trans_le (le_of_not_gt hr)⟩)).elim

def transposeMap (x : Vec (V × V)) : Vec V →ₗ[ℝ] Vec V where
  toFun z := WithLp.toLp 2 fun j => ⟪col x j,z⟫
  map_add' a b := by
    apply PiLp.ext
    intro j
    exact inner_add_right _ _ _
  map_smul' a b := by
    apply PiLp.ext
    intro j
    exact inner_smul_right _ _ _

theorem eigen_exists (x : Vec (V × V)) (hs : ∀ i j, x (i,j) = x (j,i)) :
    ∃ (u : OrthonormalBasis (Fin (Fintype.card V)) ℝ (Vec V)) (σ : Fin (Fintype.card V) → ℝ),
      EigenSystem x u σ ∧ Antitone σ := by
  have h : (transposeMap x).IsSymmetric := by
    intro a b
    simp only [PiLp.inner_apply,Real.inner_apply,transposeMap,LinearMap.coe_mk,AddHom.coe_mk,
      col,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hs i j]
    ring
  have hn : Module.finrank ℝ (Vec V) = Fintype.card V := by simp [Vec]
  refine ⟨h.eigenvectorBasis hn,h.eigenvalues hn,fun i j => ?_,h.eigenvalues_antitone hn⟩
  have hh : transposeMap x (h.eigenvectorBasis hn i) =
      (h.eigenvalues hn i) • h.eigenvectorBasis hn i := by simp
  exact congrArg (fun z : Vec V => z.ofLp j) hh

theorem normalized_exists (A : Mat V) (hs : ∀ p, A p.swap = A p) :
    ∃ (u : OrthonormalBasis (Fin (Fintype.card V)) ℝ (Vec V)) (σ : Fin (Fintype.card V) → ℝ),
      EigenSystem (input A (degree A)) u σ ∧ Antitone σ := by
  apply eigen_exists
  intro i j
  have he : A (i,j) = A (j,i) := hs (j,i)
  simp [input,root,he,mul_comm]

def padded (A : Mat V) (i : V) :=
  if degree A i = 0 then meanDegree A else degree A i

theorem absolute_with_isolates (A : Mat V) (hn : ∀ p, 0 ≤ A p)
    (hs : ∀ p, A p.swap = A p) (ht : 0 < total A) :
    ∃ (u : OrthonormalBasis (Fin (Fintype.card V)) ℝ (Vec V)) (σ : Fin (Fintype.card V) → ℝ),
      EigenSystem (input A (degree A)) u σ ∧ Antitone σ ∧
      ∀ ε : ℝ, 0 ≤ ε → ∀ r : ℕ, Pseudo A (padded A) r
        (2 * total A * Real.sqrt (absoluteRank σ ε + r * ε ^ 2)) := by
  obtain ⟨u,σ,h,hanti⟩ := normalized_exists A hs
  have hv : Nonempty V := by
    by_contra he
    have : IsEmpty V := not_nonempty_iff.mp he
    simp [total] at ht
  have hc : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hdeg (i) : 0 ≤ degree A i := sum_nonneg fun _ _ => hn _
  have hmean : 0 < meanDegree A := div_pos ht hc
  have hd (i) : 0 < padded A i := by
    unfold padded
    split
    · exact hmean
    · exact lt_of_le_of_ne (hdeg i) (Ne.symm ‹_›)
  have hm : mass (padded A) ≤ 2 * total A := by
    calc
      _ ≤ ∑ i, (degree A i + meanDegree A) := by
        apply sum_le_sum
        intro i _
        unfold padded
        split <;> linarith [hdeg i]
      _ = _ := by
        rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,meanDegree,
          mul_div_cancel₀ _ hc.ne',two_mul]
        exact congrArg (· + total A) (mass_degree A)
  have he : input A (padded A) = input A (degree A) := by
    apply PiLp.ext
    rintro ⟨i,j⟩
    by_cases hz : A (i,j) = 0
    · simp [input,hz]
    have hx : 0 < A (i,j) := lt_of_le_of_ne (hn _) (Ne.symm hz)
    have hi : 0 < degree A i := hx.trans_le
      (single_le_sum (f := fun v => A (i,v)) (fun v _ => hn _) (mem_univ _))
    have hj : 0 < degree A j := (hx.trans_eq (hs (j,i))).trans_le
      (single_le_sum (f := fun v => A (j,v)) (fun v _ => hn _) (mem_univ _))
    simp [input,root,padded,hi.ne',hj.ne']
  refine ⟨u,σ,h,hanti,fun ε hε r => ⟨hd,?_⟩⟩
  let S := univ.filter (fun i => ε < |σ i|)
  have hin (i) (hi : i ∈ S) : ε^2 ≤ σ i ^ 2 := by
    rw [← sq_abs (σ i)]
    exact pow_le_pow_left₀ hε (mem_filter.mp hi).2.le 2
  have hout (i) (hi : i ∉ S) : σ i ^ 2 ≤ ε ^ 2 := by
    have hh : |σ i| ≤ ε := le_of_not_gt (fun hlt => hi (mem_filter.mpr ⟨mem_univ _,hlt⟩))
    rw [← sq_abs (σ i)]
    exact pow_le_pow_left₀ (abs_nonneg _) hh 2
  obtain ⟨W,hw,hb⟩ := col_bound A hd r
  rw [he] at hb ⊢
  apply mul_le_mul hm _ (norm_nonneg _) (by positivity)
  apply Real.le_sqrt_of_sq_le
  apply (hb.trans (trace_bound (gram_of_eigen h) W S (ε ^ 2) hin hout)).trans
  apply add_le_add
  · exact sum_le_sum fun i _ => sub_le_self _ (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (sq_nonneg _)

end GraphRegularity
