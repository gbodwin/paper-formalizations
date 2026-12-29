import Directed.Main
import Directed.TapeLaw

namespace Directed.LDD
open Finset
variable {E K : Type} [Fintype E] [DecidableEq E]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Finset E → Prop} {b : E → K}

/-- Cost bound for every nonnegative price vector, for fixed graph and weights. -/
def Bound (A : Finset E → Prop) (b : E → K) : Prop :=
  ∀ c : E → K, (∀ e, 0 ≤ c e) → ∃ X, A X ∧ ∑ e ∈ X, c e ≤ bill c b

structure Mix (A : Finset E → Prop) (b : E → K) (I : Type) [Fintype I]
    (X : I → Finset E) (p : I → K) : Prop where
  cuts : ∀ i, A (X i)
  nn : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1
  cap : ∀ e, (∑ i, if e ∈ X i then p i else 0) ≤ b e

theorem Mix.bound {I : Type} [Fintype I] {X : I → Finset E} {p : I → K}
    (h : Mix A b I X p) : Bound A b := by
  intro c hc
  have t : ∑ i, p i * (∑ e ∈ X i, c e) ≤ ∑ i, p i * bill c b := by
    rw [← sum_mul,h.total,one_mul]
    calc
      _ = ∑ i, ∑ e, c e * (if e ∈ X i then p i else 0) := by
        apply sum_congr rfl
        intro i _
        simp only [mul_ite,mul_zero,sum_ite_mem,univ_inter,mul_sum,mul_comm]
      _ ≤ bill c b := by
        rw [sum_comm]
        exact sum_le_sum fun e _ => by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (h.cap e) (hc e)
  by_contra! no
  obtain ⟨i,hi⟩ : ∃ i, 0 < p i := by
    by_contra! none
    have := sum_nonpos (s:=univ) fun i _ => none i
    rw [h.total] at this
    exact one_pos.not_ge this
  exact t.not_gt (sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (no _ (h.cuts j)).le (h.nn j))
    ⟨i,mem_univ _,mul_lt_mul_of_pos_left (no _ (h.cuts i)) hi⟩)

abbrev Col (E : Type) := Bool ⊕ E
def matrix (A : Finset E → Prop) (i : Option (Subtype A)) : Col E → K
  | .inl true => 1
  | .inl false => -1
  | .inr e => match i with
    | none => 0
    | some X => if e ∈ X.val then -1 else 0

def rhs {A : Finset E → Prop} : Option (Subtype A) → K
  | none => 1
  | some _ => 0

def obj (b : E → K) : Col E → K
  | .inl true => 1
  | .inl false => -1
  | .inr e => -b e

variable [Fintype (Subtype A)]
omit [Fintype E] in
theorem startD (hb : ∀ e, 0 ≤ b e) :
    LP.Dual (matrix A) (obj b) rhs := by
  constructor
  · rintro (_|X) <;> simp [rhs]
  rintro (t|e)
  · cases t <;> simp [Fintype.sum_option,matrix,rhs,obj]
  simp [Fintype.sum_option,matrix,rhs,obj,hb]

omit [Fintype (Subtype A)] in
theorem startP (A : Finset E → Prop) :
    LP.Primal (matrix A) (rhs (K:=K)) (fun _ => 0) := by
  constructor
  · simp
  rintro (_|X) <;> simp [rhs]

theorem recover (h : Bound A b) {x : Col E → K} {y : Option (Subtype A) → K}
    (hx : LP.Primal (matrix A) rhs x) (hy : LP.Dual (matrix A) (obj b) y)
    (eq : ∑ j, obj b j * x j = ∑ i, rhs i * y i) :
    Mix A b (Subtype A) Subtype.val (fun i => y (some i)) := by
  obtain ⟨S,hs,z⟩ := h (fun e => x (.inr e)) (fun _ => hx.1 _)
  have f := hx.2 (some ⟨S,hs⟩)
  simp only [Fintype.sum_sum_type,Fintype.sum_bool,matrix,rhs,ite_mul,neg_mul,one_mul,zero_mul,
    sum_ite_mem,univ_inter,sum_neg_distrib] at f
  simp only [Fintype.sum_sum_type,Fintype.sum_bool,obj,neg_mul,one_mul,sum_neg_distrib,
    Fintype.sum_option,rhs,zero_mul,sum_const_zero,add_zero] at eq
  simp only [bill,mul_comm] at z
  have zero : y none = 0 := le_antisymm (by linarith) (hy.1 _)
  refine ⟨fun i => i.property,fun i => hy.1 _,?_,?_⟩
  · have u := hy.2 (.inl true)
    have v := hy.2 (.inl false)
    simp [Fintype.sum_option,obj,matrix,zero,sum_neg_distrib] at u v
    exact le_antisymm v u
  intro e
  have u := hy.2 (.inr e)
  simp only [obj,Fintype.sum_option,matrix,zero_mul,zero_add,ite_mul,neg_mul,one_mul] at u
  rw [← neg_le_neg_iff,← Finset.sum_neg_distrib]
  apply u.trans
  apply sum_le_sum
  intro i _
  split <;> simp


theorem exactMix (h : Bound A b) (hb : ∀ e, 0 ≤ b e) :
    ∃ p : Subtype A → K, Mix A b (Subtype A) Subtype.val p := by
  obtain ⟨_,_,u,v,e⟩ := LP.strong (startP A) (startD (A:=A) hb)
  exact ⟨_,recover h u v e⟩
end Directed.LDD
