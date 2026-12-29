import Additive.Counts
import Additive.Scale

namespace AdditiveLB
open Box Fintype

/-- Exact rounded number of selected demands and uniform distance constants.
The embedding lets us restrict the demands without changing the graph. -/
def Rich (W Q : Type) (k : ℕ) (ε δ C : ℝ) : Prop :=
  Nonempty (Fin ⌈(Nat.card W : ℝ)^(2-ε)⌉₊ ↪ Q) ∧
  (Nat.card W : ℝ)^δ ≤ C*k ∧ (k : ℝ) ≤ 2*(Nat.card W : ℝ)^δ

private theorem rich_scale (ε : ℝ) (l z D : ℕ) (hl : 0 < l) (hz : 0 < z)
    (hD : 0 < D) (e : ((l+1 : ℕ) : ℝ)*(2-ε) < z) (gap : 1 < ε*l) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < ε ∧ 0 < C ∧ ∃ t₀ : ℕ, ∀ t ≥ t₀,
      ∀ (W Q : Type) [Fintype W] [Fintype Q] (k : ℕ),
      card W = D*t^l → card Q = t^z → t ≤ k → k ≤ 2*t → t ≤ card W ∧ Rich W Q k ε δ C := by
  obtain ⟨j,hh⟩ := threshold 1 (2-ε) (l+1) z zero_le_one hz e
  let δ := (l : ℝ)⁻¹
  let C := (D : ℝ)^δ
  have hd : 0 < δ := by unfold δ; positivity
  have hc : 0 < C := by unfold C; positivity
  refine ⟨δ,C,hd,(inv_lt_iff_one_lt_mul₀ (by positivity)).mpr gap,hc,
    j+D,fun t ht W Q w q k hw hq kt tk ↦ ?_⟩
  have low : t ≤ card W := by
    rw [hw]
    exact (Nat.le_self_pow hl.ne' t).trans (Nat.le_mul_of_pos_left _ hD)
  have up : card W ≤ t^(l+1) := by
    rw [hw,pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  have cap := hh t _ (by omega) (by omega) up
  rw [one_mul,← hq] at cap
  have eq : (Nat.card W : ℝ)^δ = C*t := by
    rw [Nat.card_eq_fintype_card,hw,Nat.cast_mul,Nat.cast_pow,Real.mul_rpow (by positivity)
      (by positivity),← Real.rpow_natCast_mul (by positivity),show (l : ℝ)*δ = 1 from
        mul_inv_cancel₀ (by positivity),Real.rpow_one]
  have one : (1 : ℝ) ≤ C := Real.one_le_rpow (by exact_mod_cast hD) hd.le
  refine ⟨low,?_,?_,?_⟩
  · apply Function.Embedding.nonempty_of_card_le
    rw [card_fin,Nat.card_eq_fintype_card]
    exact Nat.ceil_le.mpr cap.le
  · rw [eq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast kt) hc.le
  · rw [eq]
    have : (k : ℝ) ≤ 2*t := by exact_mod_cast tk
    nlinarith

/-- Lemmas 1, 5 and 2 simultaneously, on an unbounded sequence. The Base
object generates raw B and packed B. Their route and disjointness properties
are obtained unconditionally in Routes, Packing, Turns, Counts. -/
theorem dense (ε : ℝ) (he : 0 < ε) :
    ∃ δ η C F : ℝ, 0 < δ ∧ δ < ε ∧ 0 < η ∧ η < ε ∧ 0 < C ∧ 0 < F ∧
      ∀ n₀ : ℕ, ∃ (V P : Type) (k : ℕ), Finite V ∧ Finite P ∧ 0 < k ∧
      Nonempty (Base V P k) ∧ n₀ ≤ Nat.card V ∧ n₀ ≤ Nat.card (Outer V) ∧
      Rich V P k ε δ C ∧ Rich (Outer V) (P × P) (2*k) ε η F := by
  obtain ⟨d,h⟩ := exists_nat_gt (8/ε)
  have u := (div_lt_iff₀ he).mp h
  have hd : 0 < d := by
    by_contra! le
    have hz : d = 0 := by omega
    simp [hz] at u
    linarith
  let l := vn d 1 d
  let z := pn d 1 d
  let D := 2^d*(d+2)
  have hl : 0 < l := by unfold l vn; positivity
  have hz : 0 < z := by unfold z pn; positivity
  have hD : 0 < D := by unfold D; positivity
  have leq : (l : ℝ) = (d : ℝ)^2 + 3*d + 1 := by unfold l vn; push_cast; ring
  have zeq : (z : ℝ) = 2*(d : ℝ)^2 + 3*d := by unfold z pn; push_cast; ring
  have gap : 1 < ε*l := by rw [leq]; nlinarith [mul_pos he (sq_pos_of_pos (by positivity : (0:ℝ)<d))]
  have eff : ((l+1 : ℕ) : ℝ)*(2-ε) < z := by
    push_cast
    rw [leq,zeq]
    have hr : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [mul_lt_mul_of_pos_left u (show (0 : ℝ) < d by positivity)]
  obtain ⟨δ,C,hδ,ld,hc,j,hj⟩ := rich_scale ε l z D hl hz hD eff gap
  obtain ⟨η,F,hη,lt,hf,i,hi⟩ := rich_scale ε (l*2) (z*2) (2*(D^2))
    (by positivity) (by positivity) (by positivity) (by push_cast at *; nlinarith) (by push_cast; linarith)
  refine ⟨δ,η,C,F,hδ,ld,hη,lt,hc,hf,fun n₀ ↦ ?_⟩
  let t := i+j+n₀+1
  let V := Point d (t^1) (t^d)
  let P := Pair d (t^1) (t^d)
  have ht : 0 < t := by unfold t; omega
  have a : card V = D*t^l := vertices d 1 d t
  have b : card P = t^z := pairs d 1 d t
  have c : card (Outer V) = 2*D^2*t^(l*2) := by
    unfold Outer
    rw [card_prod,card_bool,card_prod,a,pow_mul]
    ring
  have g : card (P × P) = t^(z*2) := by rw [card_prod,b,pow_mul,pow_two]
  obtain ⟨lo,r⟩ := hj t (by unfold t; omega) V P t a b le_rfl (by omega)
  obtain ⟨lo',r'⟩ := hi t (by unfold t; omega) (Outer V) (P × P) (2*t) c g (by omega) le_rfl
  have base : Base V P t := by
    have hh := build d (t^1) (t^d) (by positivity)
    simpa only [V,P,pow_one] using hh
  refine ⟨V,P,t,inferInstance,inferInstance,ht,⟨base⟩,?_,?_,r,r'⟩ <;>
    rw [Nat.card_eq_fintype_card] <;> unfold t at * <;> omega
end AdditiveLB
