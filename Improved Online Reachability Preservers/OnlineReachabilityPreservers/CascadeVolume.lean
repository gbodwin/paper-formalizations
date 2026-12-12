import OnlineReachabilityPreservers.CascadeTree

/-! The mass of the selected blocks is on the lattice scale whenever
one short active crossing supplies the two reserves. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cascade
open Finset MixedBlock OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p r k W : ℕ} {rows : Fin p → List (Fin n)}
  {T : Fin p → Finset (Fin n)}

theorem size {A : ℕ} (hn : 0 < n) (hp : 0 < p)
    (large : 72*max n p ≤ A)
    (treeBound : (A/(12*n)*(A/(36*p)))^3 ≤ n) :
    A^6 ≤ 72^6*(n^4*p^3) := by
  let D := A/(12*n)
  let L := A/(36*p)
  have upper {a : ℕ} (pos : 0 < a) (low : a ≤ A) : A ≤ 2*a*(A/a) := by
    have t := Nat.lt_mul_div_succ A pos
    rw [Nat.mul_add,Nat.mul_one] at t
    have : a ≤ a*(A/a) := Nat.le_mul_of_pos_right _ (Nat.div_pos low pos)
    rw [mul_assoc]
    omega
  have nd : A ≤ 2*(12*n)*D := upper (by positivity) (by omega)
  have pl : A ≤ 2*(36*p)*L := upper (by positivity) (by omega)
  calc
    _ = (A*A)^3 := by ring
    _ ≤ (2*(12*n)*D*(2*(36*p)*L))^3 := Nat.pow_le_pow_left (Nat.mul_le_mul nd pl) _
    _ = 24^3*72^3*(n^3*p^3)*(D*L)^3 := by ring
    _ ≤ 24^3*72^3*(n^3*p^3)*n := Nat.mul_le_mul_left _ treeBound
    _ = (24^3*72^3)*(n^4*p^3) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

theorem volume (ss : ∀ i, (rows i).Nodup) (h : Base rows k) (budget : 2*r+12 ≤ k)
    (hn : 0 < n) (hp : 0 < p)
    (slots : Fintype.card (ListBlockIndex rows W) ≤ 3*p)
    (s : Double rows W r T)
    (trigger : ∃ P x, x ∈ T P ∧ ActiveCross rows W T P x (r+3)) :
    let A := ∑ j, (marked rows W T j).length
    72*max n p ≤ A → A^6 ≤ 72^6*(n^4*p^3) := by
  intro A large
  obtain ⟨U,back⟩ := legs s trigger
  let pieces := marked rows W T
  have nd (j) : (pieces j).Nodup :=
    List.filter_sublist.nodup (List.filter_sublist.nodup (ss j.fst))
  have dis {i j : ListBlockIndex rows W} {x} (eq : i.fst = j.fst)
      (left : x ∈ pieces i) (right : x ∈ pieces j) : i = j := by
    by_contra ne
    exact splitListPaths_disjoint ne eq (List.mem_of_mem_filter left) (List.mem_of_mem_filter right)
  have good {j x y} (step : Before pieces j x y) : Leg rows T U r j.fst x y := by
    have original := (splitListPaths_disjointContiguousPieces rows W).project ss
      (listBefore_of_sublist (paths := splitListPaths rows W) (cut := pieces)
        (List.filter_sublist.nodup (ss j.fst)) List.filter_sublist step)
    exact back _ _ _ original (mem_marked.mp step.2.1).2.2
      ((mem_marked.mp step.1).2.1.trans (mem_marked.mp step.2.1).2.1.symm)
  apply size hn hp large
  let D := A/(12*n)
  let L := A/(36*p)
  have big : 3*(Fintype.card (ListBlockIndex rows W)*L+n*D) < A := by
    have d : 12*n*D ≤ A := Nat.mul_div_le ..
    have l : 36*p*L ≤ A := Nat.mul_div_le ..
    have b := Nat.mul_le_mul_right L slots
    rw [mul_assoc] at d l
    rw [mul_assoc] at b
    omega
  obtain ⟨x,seed⟩ := root pieces nd Sigma.fst (fun {_ _ _} => dis) _ (fun {_ _ _} => good) big
  exact tree h budget hp seed

end OnlineReachabilityPreservers.Cascade
