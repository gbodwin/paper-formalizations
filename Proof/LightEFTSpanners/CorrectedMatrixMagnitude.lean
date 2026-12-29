import LightEFTSpanners.CorrectedMatrixWitness

/-! Coefficient heights of the assembled matrix. Budget coefficients
use the actual integerized weights, not unit-cost rationals. -/
namespace LightEFTSpanners.SeedMatrix
open Finset Flow SimpleGraph SeedRounding StrictLP SeedBudget Raw
variable {n k H T : ℕ} {G : SimpleGraph (V n)} [DecidableRel G.Adj]
    {F E : Finset (Key n)} {w : Key n → ℕ} {e : Key n}

theorem single_bound (t i : Col n) (c : ℤ) : |(Pi.single t c : Form n) i| ≤ |c| := by
  by_cases h : i = t
  · simp [h]
  · simp [h]

theorem one_bound (i : Col n) : |one n i| ≤ 1 := by simpa [one] using single_bound none i 1
theorem edge_bound (e : Key n) (i : Col n) : |edge e i| ≤ 1 := by
  simpa [edge] using single_bound (some (.inl e)) i 1
theorem flow_bound (a b u v : V n) (i : Col n) : |flow a b u v i| ≤ 1 := by
  simpa [flow] using single_bound (some (.inr (a,b,u,v))) i 1
theorem avail_bound (F : Finset (Key n)) (e : Key n) (i : Col n) : |avail F e i| ≤ 1 := by
  unfold avail; split
  · exact one_bound _
  · exact edge_bound _ _
theorem capacity_bound (F : Finset (Key n)) (u v : V n) (i : Col n) :
    |capacity G F u v i| ≤ 1 := by
  unfold capacity; split
  · exact avail_bound _ _ _
  · simp

theorem balance_bound (a b u : V n) (k : ℕ) (i : Col n) :
    |balance k a b u i| ≤ (n:ℤ) + 2*k := by
  have hs : |∑ v, flow a b u v i| ≤ (n:ℤ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    simpa using (sum_le_sum (s:=univ) fun v _ => flow_bound a b u v i)
  have hp : |point a u - point b u| ≤ 2 := by unfold point; split <;> split <;> norm_num
  have hd := single_bound none i ((k:ℤ)*(point a u - point b u))
  rw [abs_mul,Nat.abs_cast] at hd
  have he := hd.trans (mul_le_mul_of_nonneg_left hp (Int.natCast_nonneg _))
  rw [balance,Pi.sub_apply,Finset.sum_apply]
  exact (abs_sub _ _).trans (add_le_add hs (by rwa [mul_comm (2:ℤ)]))

theorem commodity_bound (a b : V n) :
    Narrow (commodity G k F a b) (n+2*k+2) := by
  intro r hr i
  unfold commodity at hr
  split at hr
  · split at hr
    · rcases List.mem_append.mp hr with hm|hm
      · obtain ⟨⟨u,v⟩,_,hh⟩ := List.mem_flatMap.mp hm
        have h1 := flow_bound a b u v i
        have h2 := flow_bound a b v u i
        have h3 := capacity_bound (G:=G) F u v i
        have h4 := one_bound i
        simp only [cell,List.mem_cons,List.not_mem_nil,or_false] at hh
        rcases hh with rfl|rfl|rfl <;>
          simp only [Pi.sub_apply,Pi.zero_apply,Pi.add_apply] <;> simp only [abs_le] at * <;> omega
      · obtain ⟨u,_,rfl⟩ := List.mem_map.mp hm
        have hh := balance_bound a b u k i
        omega
    · obtain rfl := List.mem_singleton.mp hr
      rw [Pi.sub_apply]
      have hh := avail_bound F s(a,b) i
      have ho := one_bound i
      simp only [abs_le] at *
      omega
  · contradiction

theorem budget_bound (hf : F ⊆ E) (i : Col n) :
    |budget E w H F T i| ≤ (T:ℤ)+3*↑(H*paid w E) := by
  have hle := Nat.mul_le_mul_left H (show paid w F ≤ paid w E from sum_le_sum_of_subset hf)
  have hb := single_bound none i ((T:ℤ) - ↑(H*paid w F))
  let f : Key n → Form n := fun a => if a ∈ F then 0 else ((2:ℤ) * ↑(H*w a)) • edge a
  have hs : |∑ a ∈ E, f a i| ≤ 2 * (↑(H*paid w E):ℤ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    rw [paid,mul_sum,Nat.cast_sum,mul_sum]
    apply sum_le_sum
    intro a _
    unfold f
    split
    · simp; positivity
    · rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ 2 * ↑(H*w a))]
      exact mul_le_of_le_one_right (by positivity) (edge_bound _ _)
  change |(Pi.single none ((T:ℤ) - ↑(H*paid w F)) - ∑ a ∈ E, f a : Form n) i| ≤ _
  rw [Pi.sub_apply,Finset.sum_apply]
  have hi : |(T:ℤ) - ↑(H*paid w F)| ≤ (T:ℤ) + ↑(H*paid w E) := by rw [abs_le]; omega
  replace hb := hb.trans hi
  simp only [abs_le] at *
  omega

theorem matrix_bound (hf : F ⊆ E) :
    Narrow (constraints G k E w H F e T) (T + 3*(H*paid w E) + 2*k + n + 5) := by
  intro r hr i
  rw [constraints] at hr
  rcases List.mem_append.mp hr with hh | hh
  · rcases List.mem_append.mp hh with hm | hm
    · rcases List.mem_cons.mp hm with rfl | hm
      · have ht := budget_bound (w:=w) (T:=T) (H:=H) hf i
        omega
      · obtain rfl := List.mem_singleton.mp hm
        rw [Pi.sub_apply,Pi.add_apply]
        have ho := one_bound i
        have he := edge_bound e i
        simp only [abs_le] at *
        omega
    · obtain ⟨f,_,rfl⟩ := List.mem_map.mp hm
      have he := edge_bound f i
      omega
  · obtain ⟨p,_,hm⟩ := List.mem_flatMap.mp hh
    have h := commodity_bound _ _ r hm i
    omega

end LightEFTSpanners.SeedMatrix
