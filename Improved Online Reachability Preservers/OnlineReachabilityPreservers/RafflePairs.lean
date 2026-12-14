import OnlineReachabilityPreservers.RaffleMoment

/-! Combining arbitrary marked comparisons with the cost of clipping.
Pay for a mark only if both ends read the same path color. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Raffle
open Finset SharedBins
variable {V I Ω : Type*} [DecidableEq V] [Fintype Ω] [Nonempty Ω]
  {q u : I → ℕ} {c : ∀ i, Ω → Fin (q i)}

theorem pair {x y : V} (ne : x ≠ y) {r : ℕ} (f : V → Fin r) :
    squares {x,y} f = 2 + 2*(if f x = f y then 1 else 0) := by
  have h := increment (s := {y}) (x := x) (by simpa using ne) f (f x)
  have a := increment (s := ∅) (x := y) (by simp) f (f y)
  rw [Function.update_eq_self] at h a
  simp only [insert_empty_eq,squares,load,filter_empty,card_empty,zero_pow,
    ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,sum_const_zero,mul_zero,add_zero,zero_add] at a
  have single : squares {y} f = 1 := a
  rw [h,single]
  by_cases eq : f x = f y
  · simp [load,eq,Finset.filter_singleton]
  simp [load,eq,Ne.symm eq]

variable {T : Type*} [Fintype T] [Fintype I] [Fintype V]
  (j : T → I) (x y : T → V)

def hits (c : ∀ i, Ω → Fin (q i)) (f : V → Ω) :=
  ∑ t, if c (j t) (f (x t)) = c (j t) (f (y t)) then 1 else 0

theorem together (X : I → Finset V) (ok : Balanced c u) (ne : ∀ t, x t ≠ y t) :
    ∃ f : V → Ω, Fintype.card Ω*((∑ i, squares (X i) (c i ∘ f)) + 20*hits j x y c f) ≤
      (∑ i, (u i*(X i).card^2 + Fintype.card Ω*(X i).card)) + 20*∑ t, u (j t) := by
  let J := I ⊕ (Fin 10 × T)
  let idx : J → I := Sum.elim id (fun t => j t.2)
  let S : J → Finset V := Sum.elim X (fun t => {x t.2,y t.2})
  have bal : Balanced (q := q ∘ idx) (fun a => c (idx a)) (u ∘ idx) :=
    fun a => ok (idx a)
  obtain ⟨f,h⟩ := partial_sum S bal univ
  refine ⟨f,?_⟩
  have size (t : T) : ({x t,y t} : Finset V).card = 2 := by simp [ne t]
  have cost (t : T) := pair (ne t) (c (j t) ∘ f)
  simp only [J,univ_inter,Fintype.sum_sum_type,Fintype.sum_prod_type,S,idx,Sum.elim_inl,
    Sum.elim_inr,id_eq,Function.comp_apply,size,cost,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul] at h
  have upper := sum_le_sum (s := univ) fun i _ => Nat.add_le_add_right
    (Nat.mul_le_mul_left (u i) (show (X i).card*((X i).card-1) ≤ (X i).card^2 by
      rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le ..))) (Fintype.card Ω*(X i).card)
  unfold hits
  have cost10 : (∑ _i : Fin 10, ∑ t, if c (j t) (f (x t)) = c (j t) (f (y t)) then 1 else 0) =
      10*∑ t, if c (j t) (f (x t)) = c (j t) (f (y t)) then 1 else 0 := by simp
  simp only [sum_add_distrib,← mul_sum,← sum_mul,cost10,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h ⊢
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at upper
  nlinarith only [h,upper]

end OnlineReachabilityPreservers.Raffle
