import Weak19
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Uniform
variable {V : Type} [Fintype V] [Nonempty V]

def singletonState (V : Type) [Fintype V] [Nonempty V] : State V :=
  ⟨V,inferInstance,inferInstance,id⟩

theorem singleton_ok (G : Graph V) : ConstantOn (singletonState V).f G := by
  intro p q h k
  rw [Prod.ext (show p.1 = q.1 from h) (show p.2 = q.2 from k)]

def pad (V : Type) [Fintype V] (η : ℝ) := η / Fintype.card V

theorem pad_pos {η : ℝ} (h : 0 < η) : 0 < pad V η :=
  div_pos h (by exact_mod_cast Fintype.card_pos (α := V))

theorem pad_total (η : ℝ) : (Fintype.card V:ℝ) * pad V η = η :=
  mul_div_cancel₀ _ (by exact_mod_cast (Fintype.card_pos (α := V)).ne')

variable (G : Graph V) (find : Mat V → Cut V) {η : ℝ} (he : 0 < η)

def run (s : Bool) (he : 0 < η) (k : ℕ) (hk : 0 < k) : State V × Graph V :=
  if k < Fintype.card V then
    let P := if s then chosen G (pad V η) find k hk else weakState G (pad V η) find k hk
    (P,G.coarse P.f (show ∀ i, 0 < observed G.adj (pad V η) i from fun _ =>
      add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => G.adj_nonneg _) (pad_pos he)))
  else (singletonState V,G)

def requests (s : Bool) (η : ℝ) (k : ℕ) : ℕ :=
  if k < Fintype.card V then
    if s then ∑ i ∈ range k,
      Fintype.card ((iterate G (pad V η) find i).J × (iterate G (pad V η) find i).J)
    else k
  else 0

theorem requests_bound (s : Bool) (k : ℕ) (η : ℝ) :
    requests G find s η k ≤ (if s then Fintype.card V ^ 3 else Fintype.card V) := by
  unfold requests
  split
  next h =>
    split
    · apply le_trans (b := ∑ _ ∈ range k, Fintype.card V * Fintype.card V)
      · apply sum_le_sum
        intro i _
        rw [Fintype.card_prod]
        exact Nat.mul_le_mul (count _ _ _ _) (count _ _ _ _)
      rw [sum_const,card_range,smul_eq_mul,pow_succ,sq,mul_assoc]
      exact Nat.mul_le_mul_right _ h.le
    · exact h.le
  · exact Nat.zero_le _

theorem joint_weak (he : 0 < η) {k : ℕ} (hk : 0 < k) {B K : ℝ}
    (pr : ∃ d, Pseudo G.adj d k B) (cal : B ≤ Real.sqrt k * η)
    (hK : 0 ≤ K) (oracle : Oracle.Guarantee find K) :
    let P := (run G find false he k hk).1
    let H := (run G find false he k hk).2
    Fintype.card P.J ≤ 4^k ∧ ConstantOn P.f H ∧
      ∀ C, |rect (G.adj - H.adj) C| ≤ K*(17*η) := by
  by_cases h : k < Fintype.card V
  · rw [run,ite_eq_left h]
    exact uniform_weak G _ find (pad_pos he) (pad_total η).le hk pr cal hK oracle
  · rw [run,ite_eq_right h]
    refine ⟨(le_of_not_gt h).trans (Nat.lt_pow_self (by decide : 1 < 4)).le,singleton_ok G,?_⟩
    intro C
    change |rect (G.adj-G.adj) C| ≤ _
    rw [rect_sub,sub_self,abs_zero]
    positivity

theorem joint_strong (he : 0 < η) {k : ℕ} (hk : 0 < k) {B K : ℝ}
    (pr : ∃ d, Pseudo G.adj d (roundsNeeded k) B) (cal : B ≤ Real.sqrt k * η)
    (hK : 0 ≤ K) (oracle : Oracle.Guarantee find K) :
    let P := (run G find true he k hk).1
    let H := (run G find true he k hk).2
    Fintype.card P.J ≤ tw (5*k) ∧ ConstantOn P.f H ∧
      ∀ C, Within P.f C → tests (G.adj - H.adj) C ≤ K*(11*η) := by
  by_cases h : k < Fintype.card V
  · rw [run,ite_eq_left h]
    obtain ⟨s,t,u⟩ := uniform_strong G _ find he (pad_pos he) (pad_total η).le hk pr cal hK oracle
    exact ⟨s.trans (min_le_left _ _),t,u⟩
  · rw [run,ite_eq_right h]
    have lim : Fintype.card V ≤ tw (5*k) :=
      (le_of_not_gt h).trans ((show k ≤ 5*k by omega).trans (tw_mono.id_le _))
    refine ⟨lim,singleton_ok G,?_⟩
    intro C _
    change tests (G.adj-G.adj) C ≤ _
    simp [tests,rect]
    positivity

end GraphRegularity.Uniform
