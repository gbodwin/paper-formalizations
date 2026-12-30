import Sparse36
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.Upper.Promote
open scoped Classical
noncomputable section
namespace Plateau36
open Balanced
variable {V : Type} [Fintype V] {n K R Q d : ℕ}

theorem antitone (hk : 2 ≤ K) (hr : 4 ≤ R) (hq : R ≤ Q) :
    Review36.scale K Q d ≤ Review36.scale K R d := by
  unfold Review36.scale
  by_cases s : d ≤ R^K
  · rw [ite_eq_left s,ite_eq_left (s.trans (Nat.pow_le_pow_left hq K))]
  rw [ite_eq_right s]
  split
  · have g := lt_of_not_ge s
    have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have lower : 4^K ≤ d := (Nat.pow_le_pow_left hr K).trans g.le
    have h : (R:ℝ) ≤ Peel.root K d := by
      apply le_of_pow_le_pow_left₀ (show K ≠ 0 by omega) (by unfold Peel.root; positivity)
      rw [(Peel.bounds hk lower).2]
      exact_mod_cast g.le
    rw [Review36.power,Real.rpow_sub dp,Real.rpow_one,one_div]
    exact div_le_div_of_nonneg_left dp.le (by positivity) h
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity) (Nat.cast_le.mpr hq)

def stretch (K R : ℕ) := Uniform36.integer K (max R K)
def sampling (K R : ℕ) := if K ≤ R then R else 2*K

theorem ordered (hk : 2 ≤ K) :
    (∀ R, Monotone (stretch K R)) ∧
    ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ R ≥ 4, ∀ d ≥ N,
      (stretch K R d:ℝ) ≤ d + (4*(K:ℝ)+η)*Review36.scale K R d := by
  refine ⟨fun _ => (Uniform36.ordered hk).1 _,?_⟩
  intro η hη
  obtain ⟨N,t⟩ := (Uniform36.ordered hk).2 η hη
  refine ⟨N,fun r hr a ha => (t _ (hr.trans (le_max_left r K)) a ha).trans ?_⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (antitone hk hr (le_max_left _ _)) (by positivity))

theorem cost (hn : 0 < n) (hk : 2 ≤ K) (hr : 4 ≤ R) :
    Geometric36.cost n K K ≤ (17*C+4)*K*Z n K R := by
  have h : (n:ℝ) ≤ Z n K R := by rw [← size_eq hr];exact lower hn _ _
  have k : (2:ℝ) ≤ K := by exact_mod_cast hk
  have c : 0 ≤ C := by linarith [four]
  have b : ((2*K:ℕ):ℝ)^hPower K ≤ 2*K := by
    push_cast
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by linarith : (1:ℝ) ≤ 2*K) (show hPower K ≤ 1 by linarith [h_lt (by omega : 1 ≤ K)])
  have r : (1:ℝ) ≤ (R:ℝ)^hPower K :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ R by omega)) (by unfold hPower;positivity)
  have z : Z n K (2*K) ≤ 2*(K:ℝ)*Z n K R := by
    unfold Z Review36.size
    rw [mul_left_comm (2*(K:ℝ))]
    exact mul_le_mul_of_nonneg_left (b.trans (le_mul_of_one_le_right (by positivity) r)) (by positivity)
  have g : ((K:ℝ)+2)*n ≤ 2*K*Z n K R :=
    mul_le_mul (by linarith) h (by positivity) (by positivity)
  unfold Geometric36.cost
  linarith only [mul_le_mul_of_nonneg_left g c,
    mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ 15/2*C+2)]

def All (G S : SimpleGraph V) (K R : ℕ) := S ≤ G ∧ ∀ x y, G.Reachable x y →
  S.Reachable x y ∧ S.dist x y ≤ stretch K R (G.dist x y) ∧
  Review36.Regimes K R (G.dist x y) (S.dist x y-G.dist x y) ∧
  ∀ l, 4 ≤ l → l < K → l^K ≤ G.dist x y →
    l*(S.dist x y-G.dist x y) ≤ (4*l+104)*G.dist x y

omit [Fintype V] in
theorem read {G S : SimpleGraph V} (g : Uniform36.Uniform G S K (max R K)) : All G S K R := by
  refine ⟨g.2.1.1,?_⟩
  intro x y p
  obtain ⟨h,e⟩ := g.2.2 x y p
  have a := (g.2.1.2 x y p).2.1
  have b := le_max_left R K
  refine ⟨h,e,⟨a.two,a.three,fun l u v w => a.plateau l u v (w.trans b),
    fun l u v => a.large l u (v.trans b),fun ε u v w =>
      a.mixed ε u v (w.trans (Nat.cast_le.mpr b))⟩,?_⟩
  exact fun l u v => a.plateau l u v (v.le.trans (le_max_right _ _))

theorem full (G : SimpleGraph V) (hn : 0 < Fintype.card V) (hk : 2 ≤ K) (hr : 4 ≤ R) :
    let n := Fintype.card V
    ∃ S : History V → SimpleGraph V,
      (∀ s, All G (S s) K R ∧ Zero31.Strict G (S s) (pool s 1) (pool s 2)) ∧
      chain (p n K (sampling K R)) K (fun s => ((S s).edgeFinset.card:ℝ)) ≤
        (17*C+4)*K*Z n K R := by
  intro n
  by_cases b : K ≤ R
  · obtain ⟨S,t,u⟩ := Uniform36.full G hn hk hr
    refine ⟨S,fun s => ⟨read (by rw [max_eq_left b]; exact (t s).2.1),(t s).2.2.2⟩,?_⟩
    rw [sampling,ite_eq_left b]
    apply u.trans
    have v : (n:ℝ) ≤ Z n K R := by rw [← size_eq hr];exact lower hn _ _
    have k : (2:ℝ) ≤ K := by exact_mod_cast hk
    apply mul_le_mul_of_nonneg_right _ ((Nat.cast_nonneg _).trans v)
    linarith [mul_le_mul_of_nonneg_right four (Nat.cast_nonneg K)]
  · obtain ⟨S,t,u⟩ := Geometric36.full G hn hk (by omega : 4 ≤ K)
    refine ⟨S,fun s => ⟨read (by rw [max_eq_right (le_of_not_ge b)]; exact (t s).2.1),(t s).2.2.2⟩,?_⟩
    rw [sampling,ite_eq_right b]
    exact u.trans (cost hn hk hr)
end Plateau36
end
