import OnlineReachabilityPreservers.SeparatorGrowth

/-! After a square logarithmic number of steps, an incidence ball
has doubled or already covers more than half the system. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator
open Finset
open scoped Classical
variable {n p M D C : ℕ} {rows : Family n p}

theorem double {A : ℕ → ℕ} (incr : Monotone A) (pos : 0 < D)
    (step : ∀ i, 2*A (i+1) ≤ M → A i ≤ D*(A (i+1)-A i))
    (start : ℕ) (under : 2*A (start+D) ≤ M) : 2*A start ≤ A (start+D) := by
  have sum (j : ℕ) (small : j ≤ D) : j*A start ≤ D*(A (start+j)-A start) := by
    induction j with
    | zero => simp
    | succ i ih =>
      have h := step (start+i)
        (le_trans (Nat.mul_le_mul_left _ (incr (by omega : start+i+1 ≤ start+D))) under)
      have m := incr (show start ≤ start+i by omega)
      have m' := incr (show start+i ≤ start+i+1 by omega)
      rw [Nat.succ_mul]
      refine (Nat.add_le_add (ih (by omega)) (m.trans h)).trans_eq ?_
      rw [← Nat.mul_add]
      congr 1
      change A (start+i)-A start+(A (start+i+1)-A (start+i)) = A (start+i+1)-A start
      omega
  have := Nat.le_of_mul_le_mul_left (sum D le_rfl) pos
  have := incr (show start ≤ start+D by omega)
  omega

theorem majority {A : ℕ → ℕ} (incr : Monotone A) (base : 0 < A 0) (pos : 0 < D)
    (step : ∀ i, 2*A (i+1) ≤ M → A i ≤ D*(A (i+1)-A i)) :
    M < 2*A (Nat.log 2 M*D) := by
  by_contra! small
  have copies (j : ℕ) (hj : j ≤ Nat.log 2 M) : 2^j ≤ A (j*D) := by
    induction j with
    | zero => simpa using (show 1 ≤ A 0 from base)
    | succ j ih =>
      have less := incr (Nat.mul_le_mul_right D hj)
      rw [Nat.succ_mul] at less
      rw [pow_succ,Nat.succ_mul,Nat.mul_comm (2^j)]
      exact (Nat.mul_le_mul_left _ (ih (by omega))).trans
        (double incr pos step (j*D) ((Nat.mul_le_mul_left _ less).trans small))
  have lt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
  rw [pow_succ] at lt
  have := copies _ le_rfl
  omega

def radius (M : ℕ) : ℕ := Nat.log 2 M * (2*divisor M)

theorem ExpansionAt.large (h : ExpansionAt C rows) (ss : ∀ i, (rows i).Nodup)
    {x : Fin p × Fin n} (on : x ∈ pieceIncidences rows univ) :
    mass rows < 2*(ball (pieceIncidences rows univ) x (radius (mass rows))).card :=
  majority (ball_le _ _) (card_pos.mpr ⟨x,mem_ball.mpr (.stay on)⟩)
    (by unfold divisor; positivity) (fun _ small => (h.growth ss on small).le)

def Short (rows : Family n p) : Prop :=
  let E := pieceIncidences rows univ
  ∀ x ∈ E, ∀ y ∈ E, Walk E (radius (mass rows) + radius (mass rows)) x y

theorem ExpansionAt.short (h : ExpansionAt C rows) (ss : ∀ i, (rows i).Nodup) :
    Short rows := by
  intro x hx y hy
  let E := pieceIncidences rows univ
  let U := ball E x (radius (mass rows))
  let V := ball E y (radius (mass rows))
  have meet : ¬ Disjoint U V := by
    intro diff
    have cap : U ∪ V ⊆ E := union_subset (filter_subset _ _) (filter_subset _ _)
    have le : U.card + V.card ≤ mass rows := (card_union_of_disjoint diff).ge.trans
      ((card_le_card cap).trans_eq (pieceIncidences_card ss univ))
    have l : mass rows < 2*U.card := h.large ss hx
    have r : mass rows < 2*V.card := h.large ss hy
    omega
  obtain ⟨z,u,v⟩ := not_disjoint_iff.mp meet
  exact (mem_ball.mp u).append (mem_ball.mp v).reverse

end OnlineReachabilityPreservers.Comparison.Separator
