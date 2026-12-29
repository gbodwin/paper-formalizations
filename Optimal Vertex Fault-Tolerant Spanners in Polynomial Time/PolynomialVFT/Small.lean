import PolynomialVFT.General
noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

open Polynomial
variable [Fintype V] {p d : ℕ} [Fact p.Prime]

def full (code : Groups V p ↪ (Fin d → ZMod p)) (v : V) : (ZMod p)[X] :=
  X * message (code (partition V p v).1) + C (partition V p v).2

def small (code : Groups V p ↪ (Fin d → ZMod p)) (a : ZMod p) (v : V) :=
  (full code v).eval a

omit [DecidableEq V] in
theorem full_inj (code : Groups V p ↪ (Fin d → ZMod p)) :
    Function.Injective (full code) := by
  intro u v he
  unfold full at he
  have h2 := congrArg (fun z : (ZMod p)[X] => z.coeff 0) he
  simp only [coeff_add,coeff_X_mul_zero,coeff_C_zero,zero_add] at h2
  rw [h2] at he
  exact (partition V p).injective (Prod.ext
    (code.injective (distinct (mul_left_cancel₀ X_ne_zero (add_right_cancel he)))) h2)

omit [DecidableEq V] in
theorem small_sparse (code : Groups V p ↪ (Fin d → ZMod p)) (f : ℕ) (hd : 1 ≤ d)
    (h : 4*f*d ≤ p) : Sparse (small code) f := by
  intro u v huv
  have deg (x) : (full code x).natDegree ≤ d := by
    unfold full
    apply (natDegree_add_le _ _).trans
    apply max_le
    · apply natDegree_mul_le.trans
      rw [natDegree_X]
      unfold message
      have hm : ∀ z : Fin d → ZMod p, (message z).natDegree ≤ d-1 := fun _ =>
        natDegree_sum_le_of_forall_le _ _ fun i _ =>
          (natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt i.isLt)
      exact (Nat.add_le_add_left (hm _) 1).trans (by omega)
    · simp
  rw [ZMod.card,count_def]
  refine le_trans (Nat.mul_le_mul_left _ ?_) h
  have hn := sub_ne_zero.mpr ((full_inj code).ne huv)
  apply le_trans _ ((natDegree_sub_le _ _).trans (max_le (deg u) (deg v)))
  apply card_le_degree_of_subset_roots
  intro a ha
  exact (mem_roots hn).mpr (by
    rw [IsRoot.def,eval_sub,sub_eq_zero]
    exact (mem_filter.mp ha).2)

omit [DecidableEq V] in
theorem small_balanced (code : Groups V p ↪ (Fin d → ZMod p)) {f : ℕ}
    (hn : f ≤ Fintype.card V) (hp : f ≤ p) : Balanced (small code) f := by
  have he : small code = fun a v =>
      a * (message (code (partition V p v).1)).eval a + (partition V p v).2 := by
    funext a v
    simp [small,full]
  rw [he]
  exact balanced_offset (I := ZMod p) (partition V p)
    (fun a z => a * (message (code z)).eval a) f (group_bound hn hp)

theorem improved (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (hw : ∀ e, 0 ≤ w e) (k f D : ℕ) (hk : 1 ≤ k) (hf : 1 ≤ f)
    (hn : f ≤ Fintype.card V) (hd : 1 ≤ D) (hpoly : Fintype.card V ≤ f^D) :
    ∃ (p : ℕ) (hp : p.Prime), let _ : Fact p.Prime := ⟨hp⟩
    ∃ code : Groups V p ↪ (Fin D → ZMod p),
      4*f*D < p ∧ p ≤ 8*D*f ∧ Final G w k f (2*D) (small code) := by
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (4*f*D) (by positivity)
  have : Fact p.Prime := ⟨hp⟩
  have he : Fintype.card (Groups V p) ≤ Fintype.card (ZMod p)^D := by
    rw [Fintype.card_fin,ZMod.card]
    have hs : Fintype.card V / p < Fintype.card V :=
      Nat.div_lt_self (by omega) hp.one_lt
    exact hs.trans_le (hpoly.trans (Nat.pow_le_pow_left (by nlinarith) _))
  let code := encode (ZMod p) D he
  refine ⟨p,hp,code,hlo,by nlinarith,?_⟩
  exact assembled G w hw k f (2*D) hk hf hn _ (small_balanced code hn (by nlinarith))
    (small_sparse code f hd hlo.le) (by rw [ZMod.card]; nlinarith)

end PolynomialVFT
