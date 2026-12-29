import Layered
/-! The layered family built directly from the reviewed Lemma 4 digits. -/
namespace Layered
open AdditiveLB AdditiveLB.Box Fintype Segments

theorem size {d t : ℕ} (ht : 4 ≤ t) :
    t^(dim d+2) ≤ card (V (t^dim d) t) ∧
    card (V (t^dim d) t) ≤ 4*t^(dim d+2) ∧
    card (V (t^dim d) t) ≤ t^(dim d+3) := by
  unfold V
  rw [card_prod,card_fin,card_fin,pow_add,pow_add]
  have h : (t+1)*(t+1) ≤ 4*t^2 := by nlinarith
  have h' : 4*t^2 ≤ t^3 := by rw [pow_succ' t 2]; exact Nat.mul_le_mul_right _ ht
  have a : t^2 ≤ (t+1)*(t+1) := by nlinarith
  rw [show (t+1)*t^dim d*(t+1) = t^dim d*((t+1)*(t+1)) by ring,
    show 4*(t^dim d*t^2) = t^dim d*(4*t^2) by ring]
  exact ⟨Nat.mul_le_mul_left _ a,Nat.mul_le_mul_left _ h,Nat.mul_le_mul_left _ (h.trans h')⟩

def digitsFree (d t : ℕ) (ht : d+1 < t) : Free (Dir d (t^d)) (t^dim d) t where
  a := ⟨number t,number_inj (by omega) (pow_pos (by omega) _)⟩
  bounds := fun i ↦ ⟨(number_bound d t ht i).1,(number_bound d t ht i).2.le⟩
  avg := average (by omega) (pow_pos (by omega) _)

theorem family (ε : ℝ) (he : 0 < ε) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < ε ∧ 0 < C ∧ ∀ n₀ : ℕ,
      ∃ (N k : ℕ) (I : Type) (_ : Fintype I) (A : Free I N k),
      0 < k ∧ n₀ ≤ Nat.card (V N k) ∧ Rich (V N k) (Fin N × I) k ε δ C ∧
      (∀ p, Unique (graph A) (route A p) k) ∧
      Function.Injective (fun p ↦ s(route A p 0,route A p k)) ∧
      Function.Injective (@keep (V N k) (Fin N × I) k (route A)) := by
  obtain ⟨d,hd⟩ := exists_nat_gt (11/ε)
  have hr : 11 < d*ε := (div_lt_iff₀ he).mp hd
  have h : 0 < d := by
    by_contra! le
    rw [show d = 0 by omega,Nat.cast_zero,zero_mul] at hr
    norm_num at hr
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast h
  have de : (dim d : ℝ) = (d:ℝ)^2+3*d+1 := by unfold dim; push_cast; ring
  have gap : 1 < ε*((dim d+2 : ℕ):ℝ) := by
    push_cast
    rw [de]
    nlinarith [mul_nonneg he.le (sq_nonneg (d:ℝ))]
  have ex : ((dim d+3 : ℕ):ℝ)*(2-ε) < ((dim d+d*d : ℕ):ℝ) := by
    push_cast
    rw [de]
    nlinarith [mul_lt_mul_of_pos_right hr (show (0:ℝ)<d by linarith)]
  obtain ⟨j,hj⟩ := threshold 1 (2-ε) (dim d+3) (dim d+d*d) zero_le_one (by positivity) ex
  let δ := ((dim d+2 : ℕ):ℝ)⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,4^δ,hδ,(inv_lt_iff_one_lt_mul₀ (by positivity)).mpr gap,by positivity,?_⟩
  intro n₀
  let t := d+j+n₀+4
  have ht : 4 ≤ t := by unfold t; omega
  have pt : 0 < t := by omega
  let N := t^dim d
  let A := digitsFree d t (by unfold t; omega)
  let n := card (V N t)
  have b := size (d := d) ht
  have tn : t ≤ n := (Nat.le_self_pow (show dim d+2 ≠ 0 by omega) t).trans b.1
  have n1 : 1 ≤ n := by omega
  have p : card (Fin N × Dir d (t^d)) = t^(dim d+d*d) := by
    unfold Dir N
    rw [card_prod,card_fin,card_fun,card_fin,card_fin,← pow_mul,pow_add]
  have cap := hj t n (by unfold t; omega) n1 b.2.2
  rw [one_mul,← p] at cap
  have pow : ((t^(dim d+2):ℕ):ℝ)^δ = t := by
    rw [Nat.cast_pow,← Real.rpow_natCast_mul (by positivity)]
    unfold δ
    rw [mul_inv_cancel₀ (by positivity),Real.rpow_one]
  have low := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ ↑(t^(dim d+2):ℕ))
    (by exact_mod_cast b.1 : ((t^(dim d+2):ℕ):ℝ) ≤ n) hδ.le
  rw [pow] at low
  have high := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ n)
    (by exact_mod_cast b.2.1 : (n:ℝ) ≤ ↑(4*t^(dim d+2):ℕ)) hδ.le
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by positivity) (by positivity),pow] at high
  refine ⟨N,t,Dir d (t^d),inferInstance,A,pt,?_,?_,geodesic A,pairs A pt,disjoint A⟩
  · rw [Nat.card_eq_fintype_card]
    exact le_trans (by unfold t; omega : n₀ ≤ t) tn
  · unfold Rich
    rw [Nat.card_eq_fintype_card]
    refine ⟨Function.Embedding.nonempty_of_card_le ?_,high,low.trans ?_⟩
    · rw [card_fin]
      exact Nat.ceil_le.mpr cap.le
    · have p0 : 0 ≤ (n:ℝ)^δ := by positivity
      change (n:ℝ)^δ ≤ 2*(n:ℝ)^δ
      linarith
end Layered
