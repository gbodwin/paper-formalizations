import GraphRegularity.Threshold
open scoped RealInnerProductSpace
open Finset
noncomputable section
namespace GraphRegularity.Words
abbrev Word (k q : ℕ) := Fin k → Fin q
variable {k q : ℕ}

def link (x y : Fin q) : ℝ := if x = y then 0 else 1
def adj (k q : ℕ) : Mat (Word k q) := fun p => ∏ i, link (p.1 i) (p.2 i)

theorem link_sum (x : Fin q) : ∑ y, link x y = (q:ℝ) - 1 := by
  have e (y) : link x y = 1 - if x = y then (1:ℝ) else 0 := by
    unfold link
    split <;> simp
  simp_rw [e]
  rw [sum_sub_distrib,Fintype.sum_ite_eq]
  simp

theorem regular (x : Word k q) : degree (adj k q) x = ((q:ℝ)-1)^k := by
  unfold degree adj
  rw [← Fintype.prod_sum (fun i y => link (x i) y)]
  simp [link_sum]

theorem symmetric (p : Word k q × Word k q) : adj k q p.swap = adj k q p := by
  apply prod_congr rfl
  intro i _
  simp [link,eq_comm]

theorem binary (p : Word k q × Word k q) : adj k q p = 0 ∨ adj k q p = 1 := by
  by_cases h : ∃ i, p.1 i = p.2 i
  · obtain ⟨i,hi⟩ := h
    exact Or.inl (prod_eq_zero (mem_univ i) (by simp [link,hi]))
  · push Not at h
    right
    simp [adj,link,h]

theorem constant_basis (a : Fin q) :
    ∃ b : OrthonormalBasis (Fin q) ℝ (Vec (Fin q)), ∀ i, b a i = 1 / Real.sqrt q := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast a.pos
  let v : Vec (Fin q) := WithLp.toLp 2 fun _ => 1 / Real.sqrt q
  have hn : ‖v‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,EuclideanSpace.real_norm_sq_eq]
    simp [v,Real.sq_sqrt hq.le,hq.ne']
  have ho : Orthonormal ℝ (({a} : Set (Fin q)).domRestrict (fun _ => v)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [ite_eq_left (Subsingleton.elim i j)]
    change ⟪v,v⟫ = _
    rw [real_inner_self_eq_norm_sq,hn,one_pow]
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    finrank_euclideanSpace ho
  exact ⟨b,fun i => by rw [hb a (Set.mem_singleton _)]⟩

def value (a i : Fin q) : ℝ := if i = a then (q:ℝ)-1 else -1

theorem base_eig (a : Fin q) (b : OrthonormalBasis (Fin q) ℝ (Vec (Fin q)))
    (hb : ∀ i, b a i = 1 / Real.sqrt q) (i j : Fin q) :
    ∑ y, link y j * b i y = value a i * b i j := by
  have hh (y : Fin q) : link y j * b i y =
      b i y - if j = y then b i y else 0 := by
    by_cases h : j = y
    · simp [link,h]
    · simp [link,h,Ne.symm h]
  simp_rw [hh]
  rw [sum_sub_distrib,Fintype.sum_ite_eq]
  by_cases hi : i = a
  · subst i
    simp [hb,value]
    ring
  · have h0 := (orthonormal_iff_ite.mp b.orthonormal) a i
    rw [ite_eq_right (Ne.symm hi),PiLp.inner_apply] at h0
    simp_rw [Real.inner_apply,hb,← mul_sum] at h0
    have hq : 0 < (q:ℝ) := by exact_mod_cast a.pos
    have hz := (mul_eq_zero.mp h0).resolve_left (by positivity)
    simp [hz,value,hi]

def tensor (b : OrthonormalBasis (Fin q) ℝ (Vec (Fin q))) (i : Word k q) :
    Vec (Word k q) := WithLp.toLp 2 fun x => ∏ j, b (i j) (x j)

theorem tensor_ortho (b : OrthonormalBasis (Fin q) ℝ (Vec (Fin q))) :
    Orthonormal ℝ (tensor (k := k) b) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [PiLp.inner_apply]
  have hh (l : Fin k) : ∑ y, b (i l) y * b (j l) y = if i l = j l then 1 else 0 := by
    simpa only [PiLp.inner_apply,Real.inner_apply] using
      (orthonormal_iff_ite.mp b.orthonormal) (i l) (j l)
  simp only [tensor,WithLp.ofLp_toLp,Real.inner_apply,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun l y => b (i l) y * b (j l) y)]
  simp_rw [hh]
  rw [prod_boole]
  simp [funext_iff]

def tensorBasis (k : ℕ) (b : OrthonormalBasis (Fin q) ℝ (Vec (Fin q))) :
    OrthonormalBasis (Word k q) ℝ (Vec (Word k q)) :=
  OrthonormalBasis.mk (tensor_ortho b) (by
    apply le_of_eq
    symm
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card (tensor_ortho b).linearIndependent,finrank_euclideanSpace])

def spectrum (a : Fin q) (i : Word k q) := (∏ l, value a (i l)) / ((q:ℝ)-1)^k

theorem eigensystem (hq : 1 < (q:ℝ)) (a : Fin q)
    (b : OrthonormalBasis (Fin q) ℝ (Vec (Fin q))) (hb : ∀ i, b a i = 1 / Real.sqrt q) :
    EigenSystem (input (adj k q) (degree (adj k q))) (tensorBasis k b) (spectrum a) := by
  intro i j
  have hd := pow_pos (sub_pos.mpr hq) k
  have hh : ∑ x, adj k q (x,j) * tensor b i x =
      (∏ l, value a (i l)) * tensor b i j := by
    simp only [adj,tensor,WithLp.ofLp_toLp,← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun l y => link y (j l) * b (i l) y)]
    simp_rw [base_eig a b hb]
  simp only [PiLp.inner_apply,Real.inner_apply,col,input,WithLp.ofLp_toLp,root,
    regular,Real.sqrt_mul_self hd.le,tensorBasis,OrthonormalBasis.coe_mk,spectrum]
  simp_rw [div_mul_eq_mul_div,← sum_div,hh]

end GraphRegularity.Words
