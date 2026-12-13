import OnlineReachabilityPreservers.NarrowBudgetTree
import OnlineReachabilityPreservers.CascadeVolume
import OnlineReachabilityPreservers.RowBandRange

/-! An upper bound on incidences with returns using h other labels.
In the range p^3 ≤ n^2 their number is linear in n. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.NarrowBudget
open Finset Detour OrderedExpansion
local notation "Before" => SourceAudit.BeforeIn
variable {n p h k W : ℕ} {rows mid kept : Fin p → List (Fin n)}
  {i j a b c d : Fin p} {x y z t u v : Fin n}
open HalfCrossing

theorem size {A : ℕ} (hn : 0 < n) (hp : 0 < p)
    (large : 72*max n p ≤ A)
    (treeBound : (A/(12*n)*(A/(36*p)))^2 ≤ p) :
    A^4 ≤ 72^4*(n^2*p^3) := by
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
    _ = (A*A)^2 := by ring
    _ ≤ (2*(12*n)*D*(2*(36*p)*L))^2 := Nat.pow_le_pow_left (Nat.mul_le_mul nd pl) _
    _ = 24^2*72^2*(n^2*p^2)*(D*L)^2 := by ring
    _ ≤ 24^2*72^2*(n^2*p^2)*p := Nat.mul_le_mul_left _ treeBound
    _ = (24^2*72^2)*(n^2*p^3) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

theorem volume (ss : ∀ i, (rows i).Nodup)
    (sm : ∀ i, (mid i).Sublist (rows i)) (sk : ∀ i, (kept i).Sublist (mid i))
    (first : Reserve rows mid h) (second : Reserve mid kept h)
    (base : Support rows kept k) (budget : h+4 ≤ k)
    (hn : 0 < n) (hp : 0 < p)
    (slots : Fintype.card (ListBlockIndex kept W) ≤ 3*p)
    (T : Fin p → Finset (Fin n)) (incl : ∀ i, T i ⊆ (kept i).toFinset)
    (returns : ∀ i x, x ∈ T i → Cross kept W i x h) :
    let A := ∑ i, (T i).card
    72*max n p ≤ A → A^4 ≤ 72^4*(n^2*p^3) := by
  intro A large
  let pieces := marked kept W T
  have simple (i) := ((sk i).trans (sm i)).nodup (ss i)
  have nd (j) : (pieces j).Nodup :=
    List.filter_sublist.nodup (List.filter_sublist.nodup (simple j.fst))
  have total : (∑ j, (pieces j).length) = A := by
    change (∑ j : Σ i : Fin p, Fin (blockCount (kept i).toFinset W),
      (pieces j).length) = _
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => MixedBlock.mass _ (simple i) _ (incl i) W
  have dis {i j : ListBlockIndex kept W} {x} (eq : i.fst = j.fst)
      (left : x ∈ pieces i) (right : x ∈ pieces j) : i = j := by
    by_contra ne
    exact splitListPaths_disjoint ne eq (List.mem_of_mem_filter left) (List.mem_of_mem_filter right)
  have good {j x y} (step : Before pieces j x y) : Leg rows mid kept h j.fst x y := by
    have original := (splitListPaths_disjointContiguousPieces kept W).project simple
      (listBefore_of_sublist (paths := splitListPaths kept W) (cut := pieces)
        (List.filter_sublist.nodup (simple j.fst)) List.filter_sublist step)
    exact legs ss sm sk first second original
      ((mem_marked.mp step.1).2.1.trans (mem_marked.mp step.2.1).2.1.symm)
      (returns _ _ (mem_marked.mp step.2.1).2.2)
  apply NarrowBudget.size hn hp large
  let D := A/(12*n)
  let L := A/(36*p)
  have big : 3*(Fintype.card (ListBlockIndex kept W)*L+n*D) < ∑ j, (pieces j).length := by
    have d : 12*n*D ≤ A := Nat.mul_div_le ..
    have l : 36*p*L ≤ A := Nat.mul_div_le ..
    have b := Nat.mul_le_mul_right L slots
    rw [mul_assoc] at d l
    rw [mul_assoc] at b
    omega
  obtain ⟨_,_,seed⟩ := root pieces nd Sigma.fst (block_parent_mono _ _)
    (fun {_ _ _} => dis) _ (fun {_ _ _} => good) big
  exact NarrowBudget.tree base budget seed

end OnlineReachabilityPreservers.NarrowBudget
