import Consequences.Tracks
import Consequences.Power
open SimpleGraph Finset Amplification Extension
open scoped Classical
namespace Consequences
noncomputable section
variable {N X k t : ℕ}
def onset (k : ℕ) := (overhead k * 48 + 343)*48^(k-1)
def loss (k : ℕ) := (onset k*2^(5*k))^2*(2*32^k)
def alpha (k : ℕ) := 1 + 1/(5*(k:ℝ))

lemma scale (hk : 0 < k) (top : N ≤ onset k*2^(5*k)*t^(5*k)) :
    (N : ℝ)^alpha k ≤ ((onset k*2^(5*k) : ℕ) : ℝ)^2 * (t^(5*k+1) : ℕ) := by
  let D := onset k*2^(5*k)
  have big : 1 ≤ (D:ℝ) := by
    have dp : 0 < D := by unfold D onset; positivity
    exact_mod_cast (show 1 ≤ D from dp)
  have e : (5*k : ℕ) * alpha k = (((5*k+1 : ℕ)) : ℝ) := by
    unfold alpha
    push_cast
    rw [mul_add,mul_one,mul_one_div_cancel (by positivity)]
  have le : alpha k ≤ 2 := by
    have kl : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
    unfold alpha
    have : 1/(5*(k:ℝ)) ≤ 1 := (div_le_one (by positivity : 0 < 5*(k:ℝ))).mpr (by linarith)
    linarith
  have low : (N : ℝ) ≤ (D:ℝ)*(t:ℝ)^(5*k) := by exact_mod_cast top
  apply (Real.rpow_le_rpow (by positivity) low (by unfold alpha; positivity)).trans
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul (by positivity),
    e,Real.rpow_natCast,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le big le).trans_eq
    (Real.rpow_two _)) (by positivity)

theorem pairwise_gain (hk : 0 < k) (hn : onset k ≤ N) (nx : N ≤ X) (cap : X ≤ N^2) :
    ∃ (G : SimpleGraph (Fin N)) (P : Finset (Fin N × Fin N)), P.card = X ∧
      ∀ H, Spans G H P (2*k-1) → (N:ℝ)^alpha k ≤ (loss k:ℝ)*H.edgeFinset.card := by
  have co : 0 < onset k := by unfold onset; positivity
  obtain ⟨t,ht,lo,hi⟩ := Threshold.choose_scale co (show 0 < 1 by decide)
    (show 0 < 5*k by positivity) (by simpa)
  rw [one_mul] at lo hi
  obtain ⟨V,inst,G,P,n,term,pc,hard⟩ := tracks t ht
  obtain ⟨M,hm,_,W,inst',F,Q,pr⟩ := amplification G P hk
  rw [n,term] at pr
  have eq : t^(5*k) = t^5*(t^5)^(k-1) := by
    rw [pow_mul,power hk]
  have tight : (overhead k * 48 + 343)*(t^5*(48*t^5)^(k-1)) ≤ N := by
    rw [eq] at lo
    rw [mul_pow]
    exact le_trans (le_of_eq (by unfold onset; ring : _ = onset k*(t^5*(t^5)^(k-1)))) lo
  have order : Fintype.card W ≤ N := pr.vertices'.trans (by
    apply le_trans _ tight
    calc
      _ = overhead k*48*(t^5*(48*t^5)^(k-1)) := by unfold overhead; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  have pairs : Q.card ≤ X := by
    apply pr.pairs'.trans
    apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ pc))
    apply le_trans _ (tight.trans nx)
    calc
      _ = 343*(t^5*(48*t^5)^(k-1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left ..)
  have space : feasible false N X := ⟨(co.trans_le hn).trans_le nx,cap⟩
  apply pad (P := Q) F (by positivity) space order pairs
  intro H hs
  have em : t^(5*k+1) ≤ 2*32^k*H.edgeFinset.card := by
    apply le_trans _ (pr.hard H hs)
    calc
      _ = t^6*(t^5)^(k-1) := by rw [pow_succ,eq]; ring
      _ ≤ _ := Nat.mul_le_mul (hard M hm) (Nat.pow_le_pow_left
        (Nat.le_mul_of_pos_left _ (by decide)) _)
  apply (scale hk hi).trans
  unfold loss
  exact_mod_cast (Nat.mul_le_mul_left ((onset k*2^(5*k))^2) em).trans_eq (mul_assoc ..).symm
end
end Consequences
