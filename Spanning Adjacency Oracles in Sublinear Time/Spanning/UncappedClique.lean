import Spanning.Graph
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Positivity

/-! PDF pp. 12–13. On K_(16t), ε=t, k=2, consider the second
oracle, bucket zero, when the positive threshold rounds up to one.
The pool consists precisely of edges touching a singleton. Sample an
ordered orientation uniformly, giving each undirected edge two tickets.
Deleting the first output H removes both tickets for each of its edges.
On any success each singleton endpoint ceases to be a singleton. -/
namespace Spanning.Uncapped
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

def tickets (S : Finset V) : Graph V :=
  univ.filter fun e => e.1 ≠ e.2 ∧ (e.1 ∈ S ∨ e.2 ∈ S)

def both (H : Graph V) := H ∪ H.image Prod.swap

/-- Probability of stopping with more than 16t² successful unoriented edges
remaining, within f trials. A successful draw changes S and continues.
A deleted draw stops immediately. -/
noncomputable def early (B : Graph V) (t : ℕ) : ℕ → Finset V → ℚ
  | 0, _ => 0
  | f+1, S =>
    let P := tickets S
    let U := P \ B
    ((if 32*t^2 < U.card then ((P ∩ B).card : ℚ) else 0) +
      ∑ e ∈ U, early B t f ((S.erase e.1).erase e.2)) / P.card

omit [Fintype V] [DecidableEq V] in
theorem endpoint {H : Graph V} {x y : V} {i : ℕ} (h : Walk H x y i) :
    x = y ∨ (∃ a, x ≠ a ∧ ((x,a) ∈ H ∨ (a,x) ∈ H)) ∧
      (∃ a, y ≠ a ∧ ((y,a) ∈ H ∨ (a,y) ∈ H)) := by
  induction h with
  | nil => exact .inl rfl
  | @edge u v h =>
    by_cases eq : u = v
    · exact .inl eq
    exact .inr ⟨⟨v,eq,.inl h⟩,⟨u,Ne.symm eq,.inr h⟩⟩
  | rev _ ih => exact ih.imp Eq.symm And.symm
  | join _ _ ha hb =>
    rcases ha with rfl|⟨a,c⟩
    · exact hb
    rcases hb with rfl|⟨_,b⟩
    · exact .inr ⟨a,c⟩
    exact .inr ⟨a,b⟩

theorem touched (S : Finset V) (H : Graph V)
    (conn : ∀ x : V, ∃ y, x ≠ y ∧ Reach H x y) :
    S.card ≤ (tickets S ∩ both H).card := by
  have h : S ⊆ (tickets S ∩ both H).image Prod.fst := by
    intro x hx
    obtain ⟨y,ne,i,w⟩ := conn x
    obtain ⟨a,na,link⟩ := ((endpoint w).resolve_left ne).1
    refine mem_image.mpr ⟨(x,a),mem_inter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,na,.inl hx⟩,?_⟩,rfl⟩
    rcases link with e|e
    · exact mem_union_left _ e
    exact mem_union_right _ (mem_image.mpr ⟨(a,x),e,rfl⟩)
  exact (card_le_card h).trans card_image_le

theorem pool_large (S : Finset V) :
    S.card * Fintype.card V ≤ (tickets S).card + S.card := by
  have sub : S ×ˢ (univ : Finset V) ⊆ tickets S ∪ S.image (fun x => (x,x)) := by
    rintro ⟨x,y⟩ h
    have a := (mem_product.mp h).1
    by_cases e : x = y
    · subst y
      exact mem_union_right _ (mem_image.mpr ⟨x,a,rfl⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e,.inl a⟩)
  simpa using (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add_left card_image_le _))

variable {t f : ℕ} {S : Finset V} {H : Graph V}

theorem pool_bounds (tp : 0 < t) (n : Fintype.card V = 16*t)
    (hs : 8*t ≤ S.card) (size : H.card ≤ (1+t)*(16*t)) :
    32*t^2 < (tickets S \ both H).card ∧ (tickets S).card ≤ 256*t^2 := by
  have a := pool_large S
  rw [n] at a
  have b := Nat.mul_le_mul_right (16*t) hs
  have c := card_le_univ S
  rw [n] at c
  have d : (both H).card ≤ (1+t)*(16*t)+(1+t)*(16*t) :=
    (card_union_le ..).trans (Nat.add_le_add size (card_image_le.trans size))
  have e := card_le_card (show tickets S ∩ both H ⊆ both H from inter_subset_right)
  have g := card_sdiff_add_card_inter (tickets S) (both H)
  have j := card_le_univ (tickets S)
  rw [Fintype.card_prod,n] at j
  constructor
  · nlinarith [Nat.mul_le_mul_left t tp]
  · nlinarith

theorem prefix_bound (tp : 0 < t) (n : Fintype.card V = 16*t)
    (size : H.card ≤ (1+t)*(16*t))
    (conn : ∀ x : V, ∃ y, x ≠ y ∧ Reach H x y)
    (hf : f ≤ 4*t) (hs : 8*t+2*f ≤ S.card) :
    (f : ℚ) ≤ 64*t*early (both H) t f S := by
  induction f generalizing S with
  | zero => simp [early]
  | succ f ih =>
    let P := tickets S
    let U := P \ both H
    let X := P ∩ both H
    have ⟨large,small⟩ := pool_bounds tp n (show 8*t ≤ S.card by omega) size
    have base : 8*t ≤ X.card := (show 8*t ≤ S.card by omega).trans (touched S H conn)
    have total : U.card + X.card = P.card := card_sdiff_add_card_inter _ _
    have cost : P.card + f*X.card ≤ 64*t*X.card := by
      have step := Nat.mul_le_mul_left (32*t) base
      have rem := Nat.mul_le_mul_right X.card (show f ≤ 32*t by omega)
      change P.card ≤ 256*t^2 at small
      nlinarith
    have cost' : (P.card:ℚ) + f*(X.card:ℚ) ≤ 64*t*X.card := by exact_mod_cast cost
    have total' : (U.card:ℚ) + X.card = P.card := by exact_mod_cast total
    have pp : 0 < (P.card:ℚ) := by exact_mod_cast (show 0 < P.card by omega)
    let g := fun e : V × V => early (both H) t f ((S.erase e.1).erase e.2)
    have sum : (U.card:ℚ)*f ≤ 64*t*(∑ e ∈ U, g e) := by
      rw [mul_sum]
      have z : (U.card:ℚ)*f = ∑ _e ∈ U, (f:ℚ) := by simp
      rw [z]
      apply sum_le_sum
      intro e _
      apply ih (by omega)
      have a := pred_card_le_card_erase (s := S) (a := e.1)
      have b := pred_card_le_card_erase (s := S.erase e.1) (a := e.2)
      omega
    rw [early]
    simp only [large, ↓reduceIte]
    rw [Nat.cast_succ,← mul_div_assoc]
    apply (le_div_iff₀ pp).mpr
    change ((f:ℚ)+1)*P.card ≤ 64*t*((X.card:ℚ) + ∑ e ∈ U, g e)
    nlinarith only [cost',sum,congrArg (fun x : ℚ => f*x) total']

/-- Conditional on ANY spanning first answer on the clique, either that
answer has already violated the first size bound or oracle two's bucket
zero exits above even the relaxed allowance εn with probability ≥ 1/16. -/
theorem clique_obstruction (tp : 0 < t) (n : Fintype.card V = 16*t)
    (conn : ∀ x : V, ∃ y, x ≠ y ∧ Reach H x y) :
    (1+t)*(16*t) < H.card ∨ 1/16 ≤ early (both H) t (4*t) univ := by
  rcases lt_or_ge ((1+t)*(16*t)) H.card with h|h
  · exact .inl h
  right
  have a := prefix_bound tp n h conn (le_refl (4*t)) (S := univ) (by rw [card_univ,n]; omega)
  push_cast at a
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < 64*t by positivity)
  linarith


theorem square_dyadic (j : ℕ) (h : 4 ≤ j) : j^2 ≤ 2^j := by
  induction j,h using Nat.le_induction with
  | base => decide
  | succ j h ih =>
    rw [pow_succ 2 j]
    nlinarith [Nat.mul_le_mul_left j h]

/-- For every positive integer overhead c, there are arbitrarily large
t with 0 < 2c log²(16t)/t ≤ 1. Any fixed positive real overhead is also
bounded by some positive integer c. -/
theorem threshold_one (c N : ℕ) (hc : 0 < c) :
    ∃ t : ℕ, N < t ∧ 0 < 2*c*(Nat.clog 2 (16*t))^2 ∧
      2*c*(Nat.clog 2 (16*t))^2 ≤ t := by
  let j := N+18*c+4
  have hj : 4 ≤ j := by unfold j; omega
  have a := square_dyadic j hj
  have b : 18*c ≤ j^2 := by
    have e : 18*c ≤ j := by unfold j; omega
    exact e.trans (by nlinarith)
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = 2^(2*j) := ⟨_,rfl⟩
  have big : N < t := by
    rw [ht]
    apply lt_of_le_of_lt _ (Nat.lt_two_pow_self (n := 2*j))
    unfold j
    omega
  have lp : 0 < Nat.clog 2 (16*t) := Nat.clog_pos (by decide) (by omega)
  refine ⟨t,big,Nat.mul_pos (Nat.mul_pos (by decide) hc) (Nat.pow_pos lp),?_⟩
  have le : Nat.clog 2 (16*t) ≤ 3*j := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    calc
      _ = 2^(4+2*j) := by rw [ht,pow_add]; rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 2*c*(3*j)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
    _ = (18*c)*j^2 := by ring
    _ ≤ 2^j*2^j := Nat.mul_le_mul (b.trans a) a
    _ = t := by rw [ht,← pow_add,← two_mul]

/-- The first-stage distribution is unrestricted beyond spanning.
Weights may represent any finite random tape law. -/
theorem joint_obstruction {A : Type} (tp : 0 < t) (n : Fintype.card V = 16*t)
    (I : Finset A) (w : A → ℚ) (wpos : ∀ i ∈ I, 0 ≤ w i)
    (total : ∑ i ∈ I, w i = 1) (first : A → Graph V)
    (conn : ∀ i ∈ I, ∀ x : V, ∃ y, x ≠ y ∧ Reach (first i) x y) :
    1/16 ≤ ∑ i ∈ I, w i * (if (1+t)*(16*t) < (first i).card then 1
      else early (both (first i)) t (4*t) univ) := by
  calc
    (1/16 : ℚ) = ∑ i ∈ I, w i * (1/16) := by rw [← sum_mul,total,one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (wpos i hi)
      split
      · norm_num
      · rename_i h
        exact (clique_obstruction tp n (conn i hi)).resolve_left h


def clique (n : ℕ) : Graph (Fin n) := univ.filter fun e => e.1 < e.2

theorem on_clique {A : Type} (tp : 0 < t)
    (I : Finset A) (w : A → ℚ) (wpos : ∀ i ∈ I, 0 ≤ w i)
    (total : ∑ i ∈ I, w i = 1) (first : A → Graph (Fin (16*t)))
    (span : ∀ i ∈ I, Spans (clique (16*t)) (first i)) :
    1/16 ≤ ∑ i ∈ I, w i * (if (1+t)*(16*t) < (first i).card then 1
      else early (both (first i)) t (4*t) univ) := by
  apply joint_obstruction tp (Fintype.card_fin _) I w wpos total first
  intro i hi x
  let y : Fin (16*t) := if x.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have ne : x ≠ y := by
    intro e
    have g := congrArg Fin.val e
    unfold y at g
    split at g <;> simp only at g <;> omega
  refine ⟨y,ne,((span i hi).2 x y).mp ?_⟩
  rcases lt_or_gt_of_ne ne with h|h
  · exact Reach.edge (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact Reach.symm (Reach.edge (mem_filter.mpr ⟨mem_univ _,h⟩))

end Spanning.Uncapped
