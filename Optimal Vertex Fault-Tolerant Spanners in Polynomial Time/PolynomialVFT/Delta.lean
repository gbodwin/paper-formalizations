import PolynomialVFT.Digits
noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

variable {q p r L d B : ℕ} [Fact p.Prime] [Fact r.Prime] [NeZero q]
variable {A : Type}

abbrev Keys (p r : ℕ) := ZMod p × Seeds r

def second (g : ZMod p ↪ (Fin d → ZMod r)) (q : ℕ) (j : Seeds r) (x : ZMod p) :=
  shrink q (affine j.2 (chunkHash g j.1 x))

def twoLevel (g : ZMod p ↪ (Fin d → ZMod r)) (q : ℕ)
    (code : A ↪ (Fin L → ZMod p)) (j : Keys p r) (x : A) :=
  second g q j.2 (chunkHash code j.1 x)

/-- Sum the two kinds of failures without making an independence assumption
about the two polynomial values within a single evaluation. -/
theorem sum_bad {I J : Type} [Fintype I] [Fintype J] (P : I × J → Prop)
    (bad : I → Prop) (a b : ℕ) (hbad : count bad ≤ b)
    (h : ∀ i, ¬bad i → count (fun j => P (i,j)) ≤ a) :
    count P ≤ Fintype.card I * a + b * Fintype.card J := by
  rw [count_prod]
  have ht (i : I) : count (fun j => P (i,j)) ≤ a + (if bad i then Fintype.card J else 0) := by
    split
    · exact (card_le_univ _).trans (Nat.le_add_left _ _)
    · exact h i ‹_›
  apply le_trans (sum_le_sum fun i _ => ht i)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,smul_eq_mul,smul_eq_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hbad) _

omit [Fact p.Prime] [NeZero q] in
theorem second_bound [NeZero p] (g : ZMod p ↪ (Fin d → ZMod r)) (s t : ZMod q)
    (x y : ZMod p) (hxy : x ≠ y) :
    count (fun j => second g q j x + s = second g q j y + t) ≤
      r^2 * (r/q + 1 + d) := by
  have hc := collisions _ _ (g.injective.ne hxy)
  refine le_trans (sum_bad _ _ (r*(r/q+1)) d hc ?_) ?_
  · intro a ha
    exact conditioned (chunkHash g a x) (chunkHash g a y) ha s t
  · rw [Fintype.card_prod,ZMod.card]
    exact le_of_eq (by ring)

omit [NeZero q] in
theorem two_bound (g : ZMod p ↪ (Fin d → ZMod r))
    (code : A ↪ (Fin L → ZMod p)) (s t : ZMod q) (x y : A) (hxy : x ≠ y) :
    count (fun j => twoLevel g q code j x + s = twoLevel g q code j y + t) ≤
      p * (r^2 * (r/q + 1 + d)) + L * r^3 := by
  have hc := collisions _ _ (code.injective.ne hxy)
  refine le_trans (sum_bad _ _ (r^2*(r/q+1+d)) L hc ?_) ?_
  · intro a ha
    exact second_bound g s t (chunkHash code a x) (chunkHash code a y) ha
  · simp only [Seeds,Fintype.card_prod,ZMod.card]
    exact le_of_eq (by ring)

theorem arithmetic_delta {q p r L d B : ℕ} (hp : 4*q*B*L ≤ p)
    (hr : 8*q*B*d ≤ r) (hd : 1 ≤ d) :
    B*q * (p * (r^2 * (r/q + 1 + d)) + L*r^3) ≤ (B+1)*(p*r^3) := by
  have h1 : 4*(B*q*L) ≤ p := by nlinarith only [hp]
  have h2 : 4*B*q*(1+d) ≤ r := by
    nlinarith only [hr,Nat.mul_le_mul_left (B*q) hd]
  have h3 := Nat.mul_div_le r q
  nlinarith only [Nat.mul_le_mul_left (r^3) h1,Nat.mul_le_mul_left (p*r^2) h2,
    Nat.mul_le_mul_left (B*p*r^2) h3,Nat.zero_le (p*r^3)]

variable [Fintype V]
def deltaHash (rank : V ≃ Fin (Fintype.card V)) (g : ZMod p ↪ (Fin d → ZMod r))
    (code : Groups V q ↪ (Fin L → ZMod p)) (j : Keys p r) (x : V) : ZMod q :=
  twoLevel g q code j (blocks rank q x).1 + (blocks rank q x).2

omit [DecidableEq V] in
theorem delta_collision (rank : V ≃ Fin (Fintype.card V))
    (g : ZMod p ↪ (Fin d → ZMod r)) (code : Groups V q ↪ (Fin L → ZMod p))
    (hp : 4*q*B*L ≤ p) (hr : 8*q*B*d ≤ r) (hd : 1 ≤ d) (u v : V) (hne : u ≠ v) :
    B*q * count (fun j => deltaHash rank g code j u = deltaHash rank g code j v) ≤
      (B+1)*Fintype.card (Keys p r) := by
  let z := blocks rank q
  by_cases he : (z u).1 = (z v).1
  · have hne' : (z u).2 ≠ (z v).2 := fun h => hne (z.injective (Prod.ext he h))
    have ht (j) : deltaHash rank g code j u ≠ deltaHash rank g code j v := by
      change twoLevel g q code j (z u).1 + (z u).2 ≠ twoLevel g q code j (z v).1 + (z v).2
      rw [he]
      exact fun h => hne' (add_left_cancel h)
    simp [count,ht]
  · have hc := two_bound g code (z u).2 (z v).2 _ _ he
    refine (Nat.mul_le_mul_left _ hc).trans ((arithmetic_delta hp hr hd).trans ?_)
    simp only [Keys,Seeds,Fintype.card_prod,ZMod.card]
    exact le_of_eq (by ring)

omit [DecidableEq V] in
theorem delta_bucket (rank : V ≃ Fin (Fintype.card V))
    (g : ZMod p ↪ (Fin d → ZMod r)) (code : Groups V q ↪ (Fin L → ZMod p))
    (j : Keys p r) (y : ZMod q) :
    count (fun x => deltaHash rank g code j x = y) ≤ Fintype.card V/q + 1 := by
  rw [count_def,← Fintype.card_fin (Fintype.card V/q+1),← card_univ]
  apply card_le_card_of_injOn (fun x => (blocks rank q x).1)
  · exact fun _ _ => mem_univ _
  · intro x hx z hz he
    have h := (mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm
    unfold deltaHash at h
    dsimp only at he
    rw [he] at h
    exact (blocks rank q).injective (Prod.ext he (add_left_cancel h))
end PolynomialVFT
