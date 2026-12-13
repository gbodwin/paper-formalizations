import OnlineReachabilityPreservers.ProfileAlternative

/-! Failure of constant retention forces all intermediate maxima
to follow one common linear expression in the two budget fractions.
The bounds below use only integer arithmetic. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Profile
open Finset
variable {N P k M t : ℕ} {half : Bool}

/-- At an interior pair (i/t,j/t), the upper bound covers every
competitor. The lower bound is attained or exceeded by an indexed
family at the same budgets. The error after rescaling is 2M/t. -/
def Grid (half : Bool) (k N P M t A : ℕ) : Prop :=
  ∀ n p i j : ℕ, n ≤ N → p ≤ P → 1 ≤ i → i < t → 1 ≤ j → j < t →
    (i*N ≤ t*n → j*P ≤ t*p →
      ∃ out : Fin p → List (Fin n), (∀ a, (out a).Nodup) ∧
        localOrderAdmissible half k out ∧
        i*A+j*(M-A) ≤ t*(∑ a, (out a).length)+2*M) ∧
    (t*n ≤ i*N → t*p ≤ j*P →
      ∀ out : Fin p → List (Fin n), (∀ a, (out a).Nodup) →
        localOrderAdmissible half k out →
        t*(∑ a, (out a).length) ≤ i*A+j*(M-A)+2*M)

theorem grid (paths : Fin P → List (Fin N)) (ss : ∀ a, (paths a).Nodup)
    (ok : localOrderAdmissible half k paths)
    (pos : 0 < ∑ a, (paths a).length)
    (top : Bound half k N P (∑ a, (paths a).length)) (pt : 0 < t) :
    let M := ∑ a, (paths a).length
    Clean half k N P M t ∨ ∃ A ≤ M, Grid half k N P M t A := by
  intro M
  have z : Clean half k N P M t ∨ Nonempty (Parts paths t M) := alternative paths ss ok pos pt
  rcases z with clean | other
  · exact .inl clean
  right
  obtain ⟨s⟩ := other
  have total := s.total
  refine ⟨s.R.card,by omega,?_⟩
  intro n p i j nx px il hi jl hj
  exact ⟨fun nf pf => s.minor ss ok il jl hi.le hj.le nf pf,
    fun nf pf => s.major ss ok top hi hj nx px nf pf⟩

/-- Failure forces almost-additivity at each complementary grid pair. -/
theorem Grid.add {A n p i j X Y : ℕ} (g : Grid half k N P M t A)
    (nx : n ≤ N) (px : p ≤ P) (il : 1 ≤ i) (hi : i < t) (jl : 1 ≤ j) (hj : j < t)
    (nf : i*N = t*n) (pf : j*P = t*p) (am : A ≤ M)
    (ltop : Bound half k n p X) (rtop : Bound half k (N-n) (P-p) Y) :
    t*M ≤ t*(X+Y)+4*M := by
  obtain ⟨L,ls,lo,ml⟩ := (g n p i j nx px il hi jl hj).1 nf.le pf.le
  have vn : (t-i)*N ≤ t*(N-n) := by rw [Nat.sub_mul,Nat.mul_sub,nf]
  have rp : (t-j)*P ≤ t*(P-p) := by rw [Nat.sub_mul,Nat.mul_sub,pf]
  obtain ⟨R,rs,ro,mr⟩ := (g (N-n) (P-p) (t-i) (t-j) (Nat.sub_le ..) (Nat.sub_le ..)
    (by omega) (by omega) (by omega) (by omega)).1 vn rp
  have sm := Nat.mul_le_mul_left t (ltop L ls lo)
  have sr := Nat.mul_le_mul_left t (rtop R rs ro)
  have eq : i*A+j*(M-A)+((t-i)*A+(t-j)*(M-A)) = t*M := calc
    _ = (t-i+i)*A + (t-j+j)*(M-A) := by ring
    _ = _ := by rw [Nat.sub_add_cancel hi.le,Nat.sub_add_cancel hj.le,← mul_add,Nat.add_sub_of_le am]
  rw [mul_add]
  omega

end OnlineReachabilityPreservers.Profile
