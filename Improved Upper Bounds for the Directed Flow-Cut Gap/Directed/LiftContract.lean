import Directed.LiftSize
namespace Directed.Potential
open Height Finset
variable {I J : Type} [Fintype I] [Fintype J] {m n k : ℕ}

structure Instance (m n : ℕ) where
  A : Fin m → Fin n → ℚ
  c : Fin m → ℚ

def Instance.Fits (p : Instance m n) (x : Fin n → ℚ) := LP.Primal p.A p.c x
def Instance.Short (p : Instance m n) (k : ℕ) := DataBound p.A p.c (fun _ => 0) k

def present (r : I ≃ Fin m) (s : J ≃ Fin n) (A : I → J → ℚ) (c : I → ℚ) :
    Instance m n := ⟨fun i j => A (r.symm i) (s.symm j),fun i => c (r.symm i)⟩

omit [Fintype I] in
theorem present_iff (r : I ≃ Fin m) (s : J ≃ Fin n) (A : I → J → ℚ)
    (c : I → ℚ) (t : Fin n → ℚ) :
    (present r s A c).Fits t ↔ LP.Primal A c (t ∘ s) := by
  have row (i : I) : ∑ j, A i j * (t ∘ s) j =
      ∑ j, A i (s.symm j) * t j :=
    Fintype.sum_equiv s _ _ (by intro j; simp)
  constructor
  · rintro ⟨p,q⟩
    refine ⟨fun j => p _,fun i => ?_⟩
    rw [row]
    simpa only [present,Equiv.symm_apply_apply] using q (r i)
  rintro ⟨p,q⟩
  refine ⟨fun j => ?_,fun i => (row (r.symm i)).ge.trans (q _)⟩
  simpa using p (s.symm j)

omit [Fintype I] [Fintype J] in
theorem present_short (r : I ≃ Fin m) (s : J ≃ Fin n) {A : I → J → ℚ}
    {c : I → ℚ} {d : J → ℚ} (h : DataBound A c d k) :
    (present r s A c).Short k :=
  ⟨fun i j => h.coeff (r.symm i) (s.symm j),fun i => h.rhs (r.symm i),fun _ => zero _⟩

def Instance.Correct (p : Instance m n) (v : Option (Fin n → ℚ)) : Prop :=
  match v with
  | none => ¬ ∃ x, p.Fits x
  | some x => p.Fits x

abbrev Solver := ∀ {m n : ℕ}, Instance m n → Option (Fin n → ℚ)
def Reliable (S : Solver) := ∀ {m n} (p : Instance m n), p.Correct (S p)

def digits (q : ℚ) := 3 * bits q + 2
def length (p : Instance m n) := m+n+2 + ∑ i, ((∑ j, digits (p.A i j)) + digits (p.c i))
def capacity (m n k : ℕ) := m+n+2 + m*(n*(3*k+5)+(3*k+5))

theorem digits_le {q : ℚ} (h : Small k q) : digits q ≤ 3*k+5 := by
  have e : max q.num.natAbs q.den < 2^(k+1) :=
    (max_le h.1 h.2).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have le := Nat.log2_lt (show max q.num.natAbs q.den ≠ 0 from
    ne_of_gt (lt_of_lt_of_le q.den_pos (le_max_right ..))) |>.mpr e
  unfold digits bits
  omega

theorem length_le {p : Instance m n} (h : p.Short k) :
    length p ≤ capacity m n k := by
  unfold length capacity
  apply Nat.add_le_add_left
  have z (i : Fin m) : ∑ j, digits (p.A i j) ≤ n*(3*k+5) :=
    (sum_le_sum (fun j _ => digits_le (h.coeff i j))).trans_eq (by simp)
  exact (sum_le_sum (fun i _ => Nat.add_le_add (z i) (digits_le (h.rhs i)))).trans_eq (by simp)

abbrev Work := ∀ {m n : ℕ}, Instance m n → ℕ
structure Polynomial (S : Solver) (work : Work) (c d : ℕ) : Prop where
  correct : Reliable S
  time : ∀ {m n} (p : Instance m n), work p ≤ c * (length p + 1)^d

theorem Polynomial.call {S : Solver} {work : Work} {c d : ℕ} (p : Polynomial S work c d)
    {q : Instance m n} (h : q.Short k) :
    q.Correct (S q) ∧ work q ≤ c * (capacity m n k + 1)^d :=
  ⟨p.correct q,(p.time q).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (length_le h) _) _))⟩
end Directed.Potential
