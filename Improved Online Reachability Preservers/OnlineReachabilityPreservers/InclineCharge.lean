import OnlineReachabilityPreservers.InclinePieces

/-! Aggregate the quadratic retention estimates without imposing
a minimum yield on every row. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Incline
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M L h : ℕ} {u : Fin p → List (Fin n)}

def factor (h : ℕ) := 625*(160*h)^2

theorem linearize {s d m k : ℕ} (pay : s^2 ≤ 625*d*m) :
    2*k*s ≤ d+625*k^2*m := by
  by_cases zero : d = 0
  · subst d
    simp at pay
    simp [pay]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero zero)
  have square : 2*d*(k*s) ≤ d^2+(k*s)^2 := by nlinarith [sq_nonneg ((d : ℤ)-k*s)]
  calc
    _ = 2*d*(k*s) := by ring
    _ ≤ d^2+(k*s)^2 := square
    _ = d^2+k^2*s^2 := by ring
    _ ≤ d^2+k^2*(625*d*m) := Nat.add_le_add_left (Nat.mul_le_mul_left _ pay) _
    _ = _ := by ring

def Large (u : Fin p → List (Fin n)) (L h M : ℕ) : Prop :=
  ∃ U : Fin p → Finset (Fin n), (∀ i, U i ⊆ mixed u i L) ∧
    (∀ i, Core (fall u i L) (rise u i L) h (U i)) ∧ M < 40*∑ i, (U i).card

theorem charge (nd : ∀ i, (u i).Nodup) (free : HalfBridgeFree (Before u) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ u i → x ∈ u j → y ∈ u i → y ∈ u j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture u P z B) (pos : 0 < L) (ph : 0 < h)
    (slots : p*L ≤ M) (upper : (∑ i, (u i).length) ≤ M)
    (many : M ≤ 20*∑ i, (mixed u i L).card) (small : ¬ Large u L h M) :
    ∃ parts : ∀ i, Slots u i L → List (Fin n), (∀ i, Packed u i L (parts i)) ∧
      M ≤ factor h * ∑ i, ∑ j, (parts i j).length := by
  choose U sub core S inc good bound using fun i =>
    dichotomy (orders u i L).1 (orders u i L).2 ph (mixed u i L)
  have few : 40*(∑ i, (U i).card) ≤ M := le_of_not_gt fun big => small ⟨U,sub,core,big⟩
  choose parts packed pay using fun i =>
    pieces (nd i) pos (inc i) (away free unique safe) (good i)
  refine ⟨parts,packed,?_⟩
  have large := sum_le_sum (s := univ) fun i _ => bound i
  rw [sum_add_distrib,← mul_sum] at large
  have room := sum_le_sum (s := univ) fun i _ => linearize (k := 160*h) (pay i)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,← mul_sum] at room
  rw [show 2*(160*h) = 160*(2*h) by ring,mul_assoc 160] at room
  unfold factor
  omega

end OnlineReachabilityPreservers.Incline
