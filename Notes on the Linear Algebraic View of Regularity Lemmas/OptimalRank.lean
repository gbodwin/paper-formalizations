import Truncate
noncomputable section
namespace Sharp
open Notes Spectral Finset Module
open scoped Classical InnerProductSpace
abbrev Sq (n : ℕ) := Mat (Fin n) (Fin n)
variable {n k : ℕ}
theorem deq (n : ℕ) :
    (fun (a b : Fin n) => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq (Fin n)) := Subsingleton.elim _ _


theorem unit_map (x : E (Fin n)) : (1 : Sq n).toEuclideanLin x = x := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,Matrix.toLin_one]
  rfl

theorem unit_mass (n : ℕ) : (F (1 : Sq n))^2 = n := by
  rw [F,Geometry.size_sq]
  change (∑ i : Fin n, ∑ j : Fin n, (1 : Sq n) i j * (1 : Sq n) i j) = n
  simp [Matrix.one_apply]

theorem unit_upper (n k : ℕ) : (topRank k (1 : Sq n))^2 ≤ k := by
  obtain ⟨Q,hq,hp,he⟩ := (FiniteMax.rank_max k (1 : Sq n)).1
  have h := test_upper Q 1 hp _ le_rfl
  have ho := orthodim Q
  rw [deq] at ho
  rw [deq] at h
  simp only [unit_map,(frame_on _).norm_eq_one,one_pow,sum_const,nsmul_eq_mul,mul_one,
    card_univ,Fintype.card_fin,ho] at h
  rw [← he,Geometry.size_sq]
  exact h.trans (Nat.cast_le.mpr hq)

theorem zero_works {e : ℝ} (he : 0 < e) (h : (k:ℝ)/e^2 ≤ n) :
    top k ((1 : Sq n)-0) ≤ e * F (1 : Sq n) := by
  rw [sub_zero,← identity]
  apply le_of_sq_le_sq _ (mul_nonneg he.le ((frob _ _).size_nn _))
  rw [mul_pow,unit_mass,mul_comm]
  exact (unit_upper n k).trans ((div_le_iff₀ (sq_pos_of_pos he)).mp h)

/-- At the paper's ceiling dimension the zero approximation already passes. -/
theorem printed_example {e : ℝ} (he : 0 < e) (k : ℕ) :
    let N := ⌈(k:ℝ)/e^2⌉₊
    (0 : Sq N).rank = 0 ∧ top k ((1 : Sq N)-0) ≤ e * F (1 : Sq N) :=
  ⟨by simp,zero_works he (Nat.le_ceil _)⟩

theorem kernel_test (B : Sq n) (h : B.rank + k ≤ n) :
    (k:ℝ) ≤ (topRank k (1-B))^2 := by
  let K := LinearMap.ker B.toEuclideanLin
  have hk : k ≤ finrank ℝ K := by
    have hd := B.toEuclideanLin.finrank_range_add_finrank_ker
    have hr := rank_eq B
    rw [deq] at hr
    rw [← hr, finrank_euclideanSpace,Fintype.card_fin] at hd
    unfold K
    omega
  let v := frame K ∘ (Fin.castLE hk)
  have ho : Orthonormal ℝ v :=
    (frame_on K).comp _ (fun _ _ eq => Fin.ext (congrArg (@Fin.val (finrank ℝ K)) eq))
  have hv (i : Fin k) : (1-B).toEuclideanLin (v i) = v i := by
    have hz : B.toEuclideanLin (v i) = 0 := (stdOrthonormalBasis ℝ K (Fin.castLE hk i)).property
    rw [map_sub,LinearMap.sub_apply,unit_map,hz,sub_zero]
  let q (i : Fin k) := tens (v i) (v i)
  let Q := ∑ i, q i
  have hr : Q.rank ≤ k := by
    simpa only [Q,card_univ,Fintype.card_fin] using rank_sum univ q
      (fun i => Matrix.rank_vecMulVec_le _ _)
  have hm : (frob (Fin n) (Fin n)).dot Q Q = k := by
    unfold Q
    rw [sum_rect]
    have cell (i : Fin k) : (frob (Fin n) (Fin n)).dot (q i) (∑ j, q j) = 1 := by
      rw [Geometry.comm,sum_rect]
      simp only [q,pair,(orthonormal_iff_ite.mp ho)]
      simp
    simp only [cell,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have hc : (frob (Fin n) (Fin n)).dot (1-B) Q = (frob (Fin n) (Fin n)).dot Q Q := by
    rw [hm,Geometry.comm]
    unfold Q
    rw [sum_rect]
    simp only [q,dot_tens]
    rw [deq]
    simp only [hv,real_inner_self_eq_norm_sq,ho.norm_eq_one,one_pow,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have ht : F Q ≤ topRank k (1-B) := (FiniteMax.rank_max k (1-B)).2 ⟨Q,hr,hc,rfl⟩
  rw [← hm,← Geometry.size_sq]
  exact pow_le_pow_left₀ (Geometry.size_nn _ _) ht _

theorem lower {e : ℝ} (he : 0 < e) (hk : 0 < k) :
    let N := ⌈(k:ℝ)/e^2⌉₊ - 1
    ∀ B : Sq N, top k (1-B) ≤ e * F (1 : Sq N) → budget e k ≤ B.rank := by
  intro N B hb
  by_contra! bad
  unfold budget at bad
  have hd : B.rank + k ≤ N := by unfold N; omega
  have hc : N < ⌈(k:ℝ)/e^2⌉₊ := by unfold N; omega
  have hlt : (N:ℝ) < k/e^2 := lt_of_not_ge (fun h => hc.not_ge (Nat.ceil_le.mpr h))
  rw [← identity] at hb
  have hu := (kernel_test B hd).trans
    (pow_le_pow_left₀ (Geometry.restricted_nn _ _ _ _) hb 2)
  rw [mul_pow,unit_mass,mul_comm] at hu
  exact (lt_div_iff₀ (sq_pos_of_pos he) |>.mp hlt).not_ge hu

/-- Exact, dimension-uniform tradeoff for a positive top count. -/
theorem universal_iff {e : ℝ} (he : 0 < e) (hk : 0 < k) (r : ℕ) :
    (∀ a b : ℕ, ∀ A : Mat (Fin a) (Fin b), ∃ B : Mat (Fin a) (Fin b),
      B.rank ≤ r ∧ top k (A-B) ≤ e * F A) ↔ budget e k ≤ r := by
  constructor
  · intro h
    let N := ⌈(k:ℝ)/e^2⌉₊ - 1
    obtain ⟨B,hb,hu⟩ := h N N 1
    exact (lower he hk B hu).trans hb
  · intro h _ _ A
    obtain ⟨B,hb,hu⟩ := upper A he hk
    exact ⟨B,hb.trans h,(identity k _).symm.le.trans hu⟩
end Sharp
