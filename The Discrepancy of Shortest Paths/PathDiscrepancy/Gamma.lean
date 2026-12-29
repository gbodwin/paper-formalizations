import PathDiscrepancy.ClassRows

/-! Appendix C. Spell out the factorization norm on the actual incidence
matrix. Ball bounds are equivalent to bounding every Euclidean row norm
of L and every Euclidean column norm of R in (C.1). -/
namespace PathDiscrepancy.Extrema
open Finset Ordered
universe u
variable {V : Type u} [DecidableEq V] [Fintype V]
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def feasible (M : Matrix V) (t : R) :=
  ∃ (k : ℕ) (left : V × V → Fin k → R) (right : Fin k → V → R) (a b : R),
    0 ≤ a ∧ 0 ≤ b ∧ a * b = t ∧
    (∀ i, ∑ z, (left i z)^2 ≤ a^2) ∧
    (∀ j, ∑ z, (right z j)^2 ≤ b^2) ∧
    ∀ i j, ∑ z, left i z * right z j = if j ∈ M i then 1 else 0

def gamma (M : Matrix V) (t : R) := feasible M t ∧ ∀ s, feasible M s → t ≤ s

omit [Fintype V] in
theorem gamma.nonneg {M : Matrix V} {t : R} (h : gamma M t) : 0 ≤ t := by
  obtain ⟨_,_,_,_,_,a,b,rfl,_⟩ := h.1
  exact mul_nonneg a b

/-- C.1, [52], in the approved order. A absorbs log m on the left,
B absorbs its square root on the right. The minimum is part of the input. -/
def Comparison (F : Class V) (G : Matrix V → R) (A B : R) :=
  ∀ M, realized R F M → gamma M (G M) ∧
    G M ≤ A * (herdisc M : R) ∧ (herdisc M : R) ≤ B * G M

def Result (F : Class V) (A B : R) (D r : ℕ) :=
  ∃ M, realized R F M ∧ ∃ t : R, gamma M t ∧
    (∀ N, realized R F N → ∀ s : R, gamma N s → s ≤ t) ∧
    (Fintype.card V:R) ≤ D * B^4 * t^4 ∧
    t^4 ≤ A^4 * (64*(r:R)^2) * (Fintype.card V:R)

theorem raised {F : Class V} {M : Matrix V} (h : realized R F M)
    (tail : SignTail.{u}) {k r : ℕ} (pos : 0 < k) (size : Fintype.card V ≤ k*k)
    (tight : k*k ≤ 4*Fintype.card V) (enough : 2*(Fintype.card V)^2 < 2^r) :
    (herdisc M : R)^4 ≤ 64*(r:R)^2*(Fintype.card V:R) := by
  have le : herdisc M ^ 4 ≤ 64*r^2*Fintype.card V := by
    calc
      _ = (herdisc M ^ 2)^2 := by ring
      _ ≤ (4*k*r)^2 := Nat.pow_le_pow_left (h.upper tail pos size enough) 2
      _ = 16*r^2*(k*k) := by ring
      _ ≤ 16*r^2*(4*Fintype.card V) := Nat.mul_le_mul_left _ tight
      _ = _ := by ring
  exact_mod_cast le

theorem maximum {F : Class V} {G : Matrix V → R} {A B : R} {D k r : ℕ}
    (comp : Comparison F G A B) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (tail : SignTail.{u}) (pos : 0 < k) (size : Fintype.card V ≤ k*k)
    (tight : k*k ≤ 4*Fintype.card V) (enough : 2*(Fintype.card V)^2 < 2^r)
    (witness : ∃ M, realized R F M ∧ lowerWitness univ univ M (Fintype.card V) D) :
    Result F A B D r := by
  classical
  let S := univ.filter (realized R F)
  have mem : ∀ M, M ∈ S ↔ realized R F M := fun M => by simp [S]
  obtain ⟨M,h,hard⟩ := witness
  have low : (Fintype.card V:R) ≤ D * (herdisc M:R)^4 := by exact_mod_cast lower hard
  obtain ⟨N,hn,top,lb,ub⟩ :=
    class_maximum S (fun x => (herdisc x:R)) G (Fintype.card V) A B D (64*(r:R)^2)
      ha hb (Nat.cast_nonneg _)
      (fun i hi => ⟨Nat.cast_nonneg _,(comp i ((mem i).mp hi)).1.nonneg⟩)
      (fun i hi => (comp i ((mem i).mp hi)).2)
      (fun i hi => raised ((mem i).mp hi) tail pos size tight enough)
      ⟨M,(mem M).mpr h,low⟩
  have rn := (mem N).mp hn
  refine ⟨N,rn,G N,(comp N rn).1,?_,lb,ub⟩
  intro i hi s hs
  exact (hs.2 _ (comp i hi).1.1).trans (top _ ((mem i).mpr hi))

end PathDiscrepancy.Extrema
