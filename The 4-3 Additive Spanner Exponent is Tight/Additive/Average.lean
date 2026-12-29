import Additive.Digits
import Additive.Scale
namespace AdditiveLB
open Box Fintype

def dim (d : ℕ) := (1+d)*d+(1+2*d)

theorem choose_dim (ε : ℝ) (he : 0 < ε) :
    ∃ d : ℕ, 0 < d ∧ (dim d : ℝ)*(1-ε) < (d : ℝ)^2 := by
  obtain ⟨d,h⟩ := exists_nat_gt (4/ε)
  have u := (div_lt_iff₀ he).mp h
  have hd : 0 < d := by
    by_contra! le
    have hz : d = 0 := by omega
    rw [hz,Nat.cast_zero,zero_mul] at u
    linarith
  refine ⟨d,hd,?_⟩
  unfold dim
  push_cast
  have hr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith [mul_lt_mul_of_pos_left u (show (0 : ℝ) < d by positivity)]

theorem number_bound (d t : ℕ) (h : d+1 < t) (a : Dir d (t^d)) :
    0 < number t a ∧ number t a < t^dim d := by
  have ht : 0 < t := by omega
  have m : 0 < t^d := by positivity
  have last : rise a < t*(t^d)^2 := lt_of_le_of_lt (Nat.sub_le _ _)
    (Nat.mul_lt_mul_of_pos_right h (by positivity))
  have cap : t^dim d = (t*t^d)^d*(t*(t^d)^2) := by unfold dim; simp only [pow_add,pow_mul]; ring
  rw [cap]
  exact digits_size (Nat.mul_pos ht m) _ _ (fun i ↦ (a i).isLt.trans_le (Nat.le_mul_of_pos_left _ ht))
    (lt_of_lt_of_le (by positivity) (rise_lo a)) last

/-- Appendix Lemma 4, indexing by the exact rounded cardinality. The
one-sided density form works even when ε exceeds one. -/
theorem average_free (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n₀ : ℕ, ∃ N ≥ n₀, ∃ k : ℕ, 0 < k ∧
      (N : ℝ)^δ = k ∧ ∃ f : Fin ⌈(N : ℝ)^(1-ε)⌉₊ ↪ ℕ,
        (∀ i, 0 < f i ∧ f i ≤ N) ∧
        ∀ a (v : Fin k → Fin ⌈(N : ℝ)^(1-ε)⌉₊), (∑ i, f (v i)) = k*f a → ∀ i, v i = a := by
  obtain ⟨d,hd,h⟩ := choose_dim ε he
  have hl : 0 < dim d := by unfold dim; omega
  have u : (dim d : ℝ)*(1-ε) < ↑(d*d : ℕ) := by simpa [pow_two] using h
  obtain ⟨s,hs⟩ := threshold 1 (1-ε) (dim d) (d*d) zero_le_one (by positivity) u
  refine ⟨(dim d : ℝ)⁻¹,by positivity,fun n₀ ↦ ?_⟩
  let t := s+d+n₀+2
  have ht : 0 < t := by unfold t; omega
  let N := t^dim d
  have lo : t ≤ N := Nat.le_self_pow hl.ne' _
  have m : 0 < t^d := by positivity
  have hh := hs t N (by unfold t; omega) (by omega) le_rfl
  rw [one_mul] at hh
  have sz : card (Fin ⌈(N : ℝ)^(1-ε)⌉₊) ≤ card (Dir d (t^d)) := by
    rw [card_fin]
    unfold Dir
    rw [card_fun,card_fin,card_fin,← pow_mul]
    exact Nat.ceil_le.mpr hh.le
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le sz
  let f : Fin ⌈(N : ℝ)^(1-ε)⌉₊ ↪ ℕ := g.trans ⟨number t,number_inj ht m⟩
  refine ⟨N,le_trans (by unfold t; omega : n₀ ≤ t) lo,t,ht,?_,f,?_,?_⟩
  · unfold N
    rw [Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),
      mul_inv_cancel₀ (by positivity),Real.rpow_one]
  · intro i
    obtain ⟨l,r⟩ := number_bound d t (by unfold t; omega) (g i)
    exact ⟨l,r.le⟩
  · intro a v eq i
    exact g.injective (average ht m (g a) (fun j ↦ g (v j)) eq i)
end AdditiveLB
