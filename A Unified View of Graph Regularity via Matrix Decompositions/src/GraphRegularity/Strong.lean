import GraphRegularity.Refine
import GraphRegularity.Bounds
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace GraphRegularity.Oracle
variable {V : Type} [Fintype V]

def budget (k : ℕ) := (width k)^4 * k

theorem width_pos (k : ℕ) : 0 < width k :=
  width_mono (Nat.zero_le k)

theorem budget_root (k : ℕ) : Real.sqrt (budget k) =
    (width k : ℝ)^2 * Real.sqrt k := by
  unfold budget
  push_cast
  rw [Real.sqrt_mul (by positivity),show (width k:ℝ)^4 = ((width k:ℝ)^2)^2 by ring,
    Real.sqrt_sq (sq_nonneg _)]

theorem tower_power (h : ℕ) : (tw h)^2 ≤ tw (h+2) := by
  calc
    _ ≤ (2^tw h)^2 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ ≤ _ := by
      rw [← pow_mul,mul_comm (tw h) 2,show tw (h+2) = 2^tw (h+1) from rfl]
      exact Nat.pow_le_pow_right (by decide) (tw_double h)

theorem width_height (k : ℕ) : width k ≤ tw (5*k) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    let h := 5*k
    have he : width k * width k ≤ tw (h+2) := by
      rw [← sq]
      exact (Nat.pow_le_pow_left ih 2).trans (tower_power h)
    have hd := tw_double (h+2)
    have hf := tw_double (h+3)
    change 2*tw (h+2) ≤ tw (h+3) at hd
    change 2*tw (h+3) ≤ tw (h+4) at hf
    have hw : width k ≤ tw (h+2) := ih.trans (tw_mono.monotone (Nat.le_add_right _ _))
    rw [width,labels_card,show 4=(2:ℕ)^2 by rfl,← pow_mul,
      show 5*(k+1)=(h+4)+1 by unfold h; omega, tw]
    apply le_trans (Nat.mul_le_mul_right _ ((Nat.lt_two_pow_self (n := width k)).le))
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem budget_height (k : ℕ) : budget k ≤ tw (5*k+6) := by
  let h := 5*k
  have hk : k ≤ tw h := (show k ≤ h by unfold h;omega).trans (tw_mono.id_le h)
  have ht : width k ^ 2 ≤ tw (h+2) :=
    (Nat.pow_le_pow_left (width_height k) 2).trans (tower_power h)
  have ht' : width k ^ 4 ≤ tw (h+4) := by
    rw [show width k^4 = (width k^2)^2 by ring]
    exact (Nat.pow_le_pow_left ht 2).trans (tower_power (h+2))
  apply le_trans _ (tower_power (h+4))
  rw [budget,sq]
  exact Nat.mul_le_mul ht' (hk.trans (tw_mono.monotone (Nat.le_add_right _ _)))

variable (G : Graph V) (d : V → ℝ) (τ : ℝ) (find : Mat V → Cut V)

theorem strong_algorithm {k : ℕ} {B K : ℝ}
    (hk : 0 < k) (h : Pseudo G.adj d (budget k) B)
    (hm : 0 < mass d) (ht : 0 < τ) (enough : B < Real.sqrt k * τ)
    (hK : 0 ≤ K) (oracle : Guarantee find K) :
    ∃ i < k, let s := run G.adj d τ find i
             let H := G.coarse s.f h.1
             s.n = width i ∧ signal G.adj d find s ≤ 2*τ ∧ ConstantOn s.f H ∧
              ∀ C, Within s.f C → tests (G.adj - H.adj) C ≤ 4 * K * τ := by
  have hr : 0 < budget k := Nat.mul_pos (pow_pos (width_pos k) _) hk
  obtain ⟨j,hj,hj'⟩ := lemma10 G.adj hr h
  let Y := approx (input G.adj d) (atom d) j
  have hy : mass d * ‖Y‖ < Real.sqrt k * τ :=
    (pseudo_mono _ h hj.le).2.trans_lt enough
  have hn (i : ℕ) (hi : i < k) :
      tests (G.adj - raw d Y) (testsAt G.adj d find (run G.adj d τ find i)) ≤ τ := by
    let s := run G.adj d τ find i
    let C := testsAt G.adj d find s
    have hu : 0 ≤ B := (mul_nonneg hm.le (norm_nonneg _)).trans h.2
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr (show (0:ℝ) < budget k by exact_mod_cast hr))
    rw [restore h.1,tests,sum_mul]
    apply (sum_le_sum fun b _ => hj' (C b)).trans
    rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin]
    have hn : (s.n:ℝ) ≤ width k := by
      unfold s
      rw [run_width]
      exact_mod_cast width_mono hi.le
    rw [budget_root]
    push_cast
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hn hn (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hu)
    rw [← sq]
    exact (mul_le_mul_of_nonneg_left enough.le (sq_nonneg _)).trans_eq (by ring)
  obtain ⟨i,hi,stop⟩ := find_good G.adj d τ find h.1 hm ht hn hy
  let s := run G.adj d τ find i
  let Z := decode d s.z
  let E := G.adj - full d Z
  have hf (p q : V × V) (hp : s.f p.1 = s.f q.1) (hq : s.f p.2 = s.f q.2) : Z p = Z q :=
    run_constant G.adj d τ find h.1 i p q (Prod.ext hp hq)
  have he (C) (hC : Within s.f C) : tests E C ≤ K * (2*τ) := by
    unfold E Z
    rw [← restore h.1]
    exact (found oracle _ _ hC).trans (mul_le_mul_of_nonneg_left stop hK)
  refine ⟨i,hi,run_width _ _ _ _ _,stop,coarse_constant _ _ _,fun C hC => ?_⟩
  let W := full d (averaged E d s.f)
  change tests (G.adj - full d (averaged G.adj d s.f)) C ≤ _
  rw [average_identity G.adj s.f h.1 hf]
  have ht' : tests (E - W) C ≤ tests E C + tests W C := by
    unfold tests
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro b _
    rw [rect_sub]
    exact abs_sub _ _
  apply ht'.trans
  exact (add_le_add (he C hC) ((averaged_tests E h.1 s.f hC).trans
    (he _ (cells_within _)))).trans_eq (by ring)

end GraphRegularity.Oracle
