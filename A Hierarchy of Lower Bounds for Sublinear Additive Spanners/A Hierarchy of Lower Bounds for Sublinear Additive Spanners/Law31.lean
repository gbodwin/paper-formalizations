import Stitch31
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.Upper.Promote
open scoped Classical
noncomputable section
namespace Zero31
open Balanced
variable {V : Type} [Fintype V] {K R n : ℕ}

theorem strict_q (hn : 0 < n) (hk : 2 ≤ K) (hr : 4 ≤ R) : q n K R 1 < 1 := by
  have np : 0 < numerator K := by
    obtain ⟨l,rfl⟩ : ∃ l, K = l+1 := ⟨K-1,by omega⟩
    rw [num_step (by omega : 1 ≤ l)]
    omega
  have dp := den_pos K
  have hp : 0 < hPower K := by unfold hPower;positivity
  have r : (1:ℝ) < R := by exact_mod_cast (show 1 < R by omega)
  have a := Real.one_lt_rpow r hp
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have he : (n:ℝ) ≤ (n:ℝ)^exponent (K+1) := by
    apply Real.self_le_rpow_of_one_le h1
    have : 1 < (2:ℝ)^(K+1) := one_lt_pow₀ (by norm_num) (by omega)
    unfold exponent
    exact le_add_of_nonneg_right (div_nonneg (by norm_num) (sub_nonneg.mpr this.le))
  have h : (n:ℝ) < Z n K R := he.trans_lt (lt_mul_of_one_lt_right (by positivity) a)
  rw [Balanced.first hn hr]
  exact (div_lt_one (lt_trans (by positivity) h)).mpr h

theorem rates (hn : 0 < n) (K R : ℕ) :
    p n K R 0 = q n K R 1 ∧ p n K R 1 = q n K R 1 ^ 2 := by
  have a := Balanced.exact hn (show Legal n K R 1 from
    fun j hj => legal_two hn K R j (by omega))
  have b := Balanced.exact hn (legal_two hn K R)
  rw [density,a,cube hn,pow_succ'] at b
  exact ⟨by simpa [density] using a,mul_left_cancel₀ (first_ok hn K R).1.ne' b⟩

theorem first_two (hn : 0 < Fintype.card V) (hk : 2 ≤ K) (R : ℕ)
    (f : Finset V → Finset V → ℝ) :
    let n := Fintype.card V
    chain (p n K R) K (fun s => f (pool s 1) (pool s 2)) =
      Zero31.mean (q n K R 1) (q n K R 1 ^ 2) f := by
  intro n
  obtain ⟨j,rfl⟩ : ∃ j, K = j+1 := ⟨K-1,by omega⟩
  rw [stable _ (by omega : 1 ≤ j) f,observe _ (i := 0) (fun A => avg A (p n (j+1) R 1) (f A)),chain]
  simp only [Zero31.mean,pool,↓reduceIte,(rates hn (j+1) R).1,(rates hn (j+1) R).2,n]

theorem identity (hn : 0 < n) (K : ℕ) (hr : 4 ≤ R) :
    (n:ℝ)/q n K R 1 = Z n K R := by
  rw [Balanced.first hn hr]
  field_simp

/-- The full level-one purchase under the actual first two steps of the history. -/
theorem level_one (G : Graph V) (hn : 0 < Fintype.card V) (hk : 2 ≤ K) (hr : 4 ≤ R) :
    let n := Fintype.card V
    ∃ P : Finset V → Finset V → Edges V,
      (∀ A B, (∀ e ∈ P A B, G.adj e.1 e.2) ∧ ∀ D : Edges V, Covers G A B (D ∪ P A B)) ∧
      chain (p n K R) K (fun s => ((P (pool s 1) (pool s 2)).card:ℝ)) ≤ 8*Z n K R := by
  intro n
  let x := q n K R 1
  have a : 0 < x := (first_ok hn K R).1
  have b : x < 1 := strict_q hn hk hr
  have h : x^3 < x := by
    rw [pow_succ]
    exact mul_lt_of_lt_one_left a (lt_trans (show x^2 < x by nlinarith) b)
  obtain ⟨P,ok,c⟩ := theorem_3_1 G a b.le (by positivity) h le_rfl
  refine ⟨P,ok,?_⟩
  rw [first_two hn hk R (fun A B => ((P A B).card:ℝ)),← identity hn K hr]
  rw [show x^3/x=x^2 by field_simp,
      show (Fintype.card V:ℝ)*x^2/x^3=(Fintype.card V:ℝ)/x by field_simp] at c
  exact c

theorem extra_cost (G : Graph V) (hn : 0 < Fintype.card V) (hk : 2 ≤ K) (hr : 4 ≤ R) :
    let n := Fintype.card V
    chain (p n K R) K (fun s => (supplement G (pool s 1) (pool s 2):ℝ)) ≤ 2*Z n K R := by
  intro n
  let x := q n K R 1
  have a : 0 < x := (first_ok hn K R).1
  have b : x < 1 := strict_q hn hk hr
  have c : x^2 ≤ x := by rw [sq];exact mul_le_of_le_one_right a.le b.le
  have h := budget G a.le b.le (by positivity : 0 ≤ x^2) (c.trans b.le)
  have u : Zero31.mean x (x^2) (fun A B => ((fringe G A B).card:ℝ)) ≤ (n:ℝ)/x := by
    apply le_of_mul_le_mul_left _ (mul_pos a (sub_pos.mpr (c.trans_lt b)))
    apply h.trans
    rw [mul_comm x, mul_assoc, mul_div_cancel₀ _ a.ne']
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left c _) (by positivity)
  rw [first_two hn hk R (fun A B => (supplement G A B:ℝ)),← identity hn K hr]
  simp only [supplement,Nat.cast_add,Zero31.mean,Promote.add,Promote.const]
  unfold Zero31.mean at u
  change (n:ℝ) + _ ≤ 2*((n:ℝ)/x)
  rw [two_mul]
  exact add_le_add ((le_div_iff₀ a).mpr (mul_le_of_le_one_right (by positivity) b.le)) u
end Zero31
end
