import Diagonals20
import Prefix20
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Calibrated
open Oracle Learn GraphRegularity.Dynamic
variable {V : Type} [Fintype V]

def weight (A : Mat V) := (total A + ∑ i, A (i,i))/2

theorem interval (A : Mat V) (ha : ∀ p, 0 ≤ A p) :
    m A ≤ weight A ∧ weight A ≤ 2 * m A := by
  have h : ∑ i, A (i,i) ≤ total A := by
    rw [total,Fintype.sum_prod_type]
    exact sum_le_sum fun i _ => single_le_sum (f:=fun j => A (i,j)) (fun _ _ => ha _) (mem_univ i)
  have u : 0 ≤ ∑ i, A (i,i) := sum_nonneg fun _ _ => ha _
  unfold weight m
  constructor <;> linarith only [h,u]

theorem no_loops (A : Mat V) (h : Pad.Simple A) : weight A = m A := by
  simp [weight,m,h.1]

theorem zero_edges (A : Mat V) (ha : ∀ p, 0 ≤ A p) (h : weight A = 0) :
    A = 0 ∧ ∀ T : Finset V, Dynamic.score A T = 0 := by
  have h0 : total A = 0 := by
    have hi := (interval A ha).1
    unfold m at hi
    exact le_antisymm (by linarith only [h,hi]) (sum_nonneg fun _ _ => ha _)
  have e : A = 0 := funext fun i =>
    (sum_eq_zero_iff_of_nonneg (fun j _ => ha j)).mp h0 i (mem_univ _)
  simp [e,Dynamic.score,rect]

theorem inclusive [Nonempty V] (A : Mat V) (find : Mat V → Cut V) {K ε C : ℝ} {a q s : ℕ}
    (ha : ∀ p, 0 ≤ A p) (hw : 0 < weight A) (he : 0 < ε)
    (hk : 0 ≤ K) (oracle : Guarantee find K) (hc : 0 ≤ C)
    (hs : ∃ d, (∀ i, 0 < d i) ∧ euclid A d s ≤ C * weight A / mass d)
    (pa : 0 < a) (factor : 4*C*(4*K+1) ≤ a) (den : 1/ε ≤ q)
    (enough : budget a q ≤ s) :
    let run := algorithm A K ε find
    let τ := slack K ε (m A)
    (∀ (ok : ℕ → Prop) (b : Bool) (S : Finset V), ok S.card →
      let T := run ok b
      ok T.card ∧ signed b (Dynamic.score A S) ≤ signed b (Dynamic.score A T) + ε*weight A) ∧
    stop A τ find ≤ factorBudget K (a^2)*q^3 ∧ capped A τ find (factorBudget K (a^2)) q := by
  obtain ⟨lo,hi⟩ := interval A ha
  have hm : 0 < m A := by linarith only [hw,hi]
  have p : paper A s (2*C) := by
    obtain ⟨d,hd,h⟩ := hs
    refine ⟨d,hd,h.trans (div_le_div_of_nonneg_right ?_ (mass_nn hd))⟩
    linarith only [mul_le_mul_of_nonneg_left hi hc]
  have z := stops A find ha hm he hk p pa (by linarith only [factor]) den enough
  refine ⟨fun ok b S hS => ?_,z,cap _ _ _ z⟩
  have e := works A find ha hm he hk oracle ok b S hS
  exact ⟨e.1,e.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left lo he.le))⟩

end GraphRegularity.Calibrated
