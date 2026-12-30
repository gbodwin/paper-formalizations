import Geometric36
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.Upper.Promote
open scoped Classical
noncomputable section
namespace Geometric36
open Balanced
variable {V : Type} [Fintype V] {n K R : ℕ}

theorem scale (hn : 0 < n) (hk : 2 ≤ K) (hr : 4 ≤ R) (small : n ≤ 4^denominator K) :
    Z n K (2*R) ≤ 8*n*(R:ℝ)^((3:ℝ)/4) := by
  have hd : (denominator K:ℝ) = (2:ℝ)^(K+1)-1 := by
    unfold denominator
    rw [Nat.cast_sub (by exact Nat.one_le_pow _ _ (by decide))]
    push_cast; rfl
  have dp : (0:ℝ) < denominator K := by exact_mod_cast den_pos K
  have x : (n:ℝ)^((1:ℝ)/denominator K) ≤ 4 := by
    apply le_trans (Real.rpow_le_rpow (by positivity) (show (n:ℝ) ≤ 4^denominator K by
      exact_mod_cast small) (by positivity))
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 4),mul_one_div,
      div_self dp.ne',Real.rpow_one]
  have h := h_lt (show 1 ≤ K by omega)
  have a : (2:ℝ)^hPower K ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by linarith : hPower K ≤ 1)
  have b : (R:ℝ)^hPower K ≤ (R:ℝ)^((3:ℝ)/4) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ R by omega)) h.le
  change (n:ℝ)^(1+1/((2:ℝ)^(K+1)-1)) * ((2*R:ℕ):ℝ)^hPower K ≤ _
  rw [← hd,Real.rpow_add (by positivity : 0 < (n:ℝ)),Real.rpow_one,Nat.cast_mul,Nat.cast_ofNat,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity : (0:ℝ) ≤ R)]
  calc
    _ ≤ n*(4:ℝ)*(2*(R:ℝ)^((3:ℝ)/4)) := by gcongr
    _ = _ := by ring

def cost (n K R : ℕ) := C*((K+2:ℝ)*n) + (15/2*C+2)*Z n K (2*R)

/-- A common output rule, evaluated at every history with original R. -/
theorem full (G : SimpleGraph V) (hn : 0 < Fintype.card V) (hk : 2 ≤ K) (hr : 4 ≤ R) :
    let n := Fintype.card V
    ∃ S : History V → SimpleGraph V,
      (∀ s, Valid G (S s) K R ∧ Uniform36.Uniform G (S s) K R ∧
        Adaptive36.Range G (S s) K R ∧ Zero31.Strict G (S s) (pool s 1) (pool s 2)) ∧
      chain (p n K (2*R)) K (fun s => ((S s).edgeFinset.card:ℝ)) ≤ cost n K R := by
  intro n
  choose S v u r t c using fun s => Uniform36.per_history G s hk hr
  refine ⟨S,fun s => ⟨v s,u s,r s,t s⟩,?_⟩
  refine (Promote.compare _ (rate_ok hn (by unfold sizeTerm;positivity) _) _ c).trans ?_
  rw [linear _ _ (fun s => C * (Promote.bill (input G) K (R-4) s:ℝ))
    (fun s => (Zero31.supplement (input G) (pool s 1) (pool s 2):ℝ)),homogeneous]
  have h := mul_le_mul_of_nonneg_left (expected (input G) hn hk hr)
    (by linarith [four] : 0 ≤ C)
  exact (add_le_add h (Zero31.extra_cost (input G) hn hk (by omega : 4 ≤ 2*R))).trans
    (le_of_eq (by unfold cost; ring))

theorem extract (P : ℕ → ℝ) (ok : ∀ j, 0 ≤ P j ∧ P j ≤ 1)
    (f : History V → ℕ) {b : ℝ} (h : chain P K (fun s => (f s:ℝ)) ≤ b) :
    ∃ s, (f s:ℝ) ≤ b := by
  by_contra! bad
  have a : (⌊b⌋₊:ℝ)+1 ≤ b := by
    rw [← constant (V := V) P K ((⌊b⌋₊:ℝ)+1)]
    apply le_trans _ h
    apply Promote.compare P ok
    intro s
    by_cases l : 0 ≤ b
    · exact_mod_cast Nat.succ_le_of_lt ((Nat.floor_lt l).mpr (bad s))
    have z := Promote.compare (V := V) P ok K (f := fun _ => 0)
      (g := fun s => (f s:ℝ)) (fun _ => Nat.cast_nonneg _)
    rw [constant] at z
    exact (l (z.trans h)).elim
  linarith [Nat.lt_floor_add_one b]

/-- Includes K = ceiling(log₂ log₂ n) and floor rounding, for K ≥ 2. -/
theorem sparse (G : SimpleGraph V) (hn : 0 < Fintype.card V) (hk : 2 ≤ K) (hr : 4 ≤ R)
    (small : Fintype.card V ≤ 4^denominator K) :
    let n := Fintype.card V
    ∃ S : SimpleGraph V, Valid G S K R ∧ Uniform36.Uniform G S K R ∧
      Adaptive36.Range G S K R ∧
      (S.edgeFinset.card:ℝ) ≤ C*((K+2:ℝ)*n) + (60*C+16)*n*(R:ℝ)^((3:ℝ)/4) := by
  intro n
  obtain ⟨S,h,c⟩ := full G hn hk hr
  obtain ⟨s,e⟩ := extract _ (rate_ok hn (by unfold sizeTerm; positivity) _)
    (fun s => (S s).edgeFinset.card) c
  refine ⟨S s,(h s).1,(h s).2.1,(h s).2.2.1,e.trans ?_⟩
  unfold cost
  have a := mul_le_mul_of_nonneg_left (scale hn hk hr small) (by linarith [four] : 0 ≤ 15/2*C+2)
  change _ ≤ C*((K+2:ℝ)*Fintype.card V) + (60*C+16)*Fintype.card V*(R:ℝ)^((3:ℝ)/4)
  linarith only [a]
end Geometric36
end
