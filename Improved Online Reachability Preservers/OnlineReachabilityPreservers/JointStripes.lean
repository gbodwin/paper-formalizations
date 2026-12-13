import OnlineReachabilityPreservers.JointTrim

/-! Count the union of the two heavy parts against one smaller maximum.
Overlapping incidences are charged only once. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Joint
open Finset
variable {n p N P k B r C : ℕ} {half : Bool}

private theorem room {x y z w : ℕ}
    (cap : x ≤ C*y) (large : z ≤ x) (small : (r+2)*C*w ≤ x) :
    (r+1)*z + (r+2)*C*w ≤ (r+2)*C*y := calc
  _ ≤ (r+1)*x+x := Nat.add_le_add (Nat.mul_le_mul_left _ large) small
  _ = (r+2)*x := by ring
  _ ≤ (r+2)*(C*y) := Nat.mul_le_mul_left _ cap
  _ = _ := by ring

theorem stripes (paths : Fin P → List (Fin N))
    (simple : ∀ i, (paths i).Nodup) (ok : localOrderAdmissible half k paths)
    (pc : 0 < C) (nu : N ≤ C*n) (pu : P ≤ C*p)
    (top : ∀ other : Fin p → List (Fin n), (∀ i, (other i).Nodup) →
      localOrderAdmissible half k other → (∑ i, (other i).length) ≤ B)
    (R V : Finset (Fin P × Fin N))
    (rs : R ⊆ pieceIncidences paths univ) (vs : V ⊆ pieceIncidences paths univ)
    (rc : (r+2)*C*(R.image Prod.fst).card ≤ P)
    (vc : (r+2)*C*(V.image Prod.snd).card ≤ N) :
    (r+1)*(R ∪ V).card ≤ (r+2)*C*B := by
  have ratio : r+1 ≤ (r+2)*C :=
    (show r+1 ≤ r+2 by omega).trans (Nat.le_mul_of_pos_right _ pc)
  obtain ⟨T,sub,fitP,fitN,mass⟩ := pack R V Prod.fst Prod.snd ratio (by omega)
    (room pu (by simpa using card_le_univ (V.image Prod.fst)) rc)
    (room nu (by simpa using card_le_univ (R.image Prod.snd)) vc)
  obtain ⟨part,ss,legal,count⟩ :=
    power_restrict_incidences paths simple ok T (sub.trans (union_subset rs vs))
  obtain ⟨out,so,lo,total⟩ := exists_disjoint_copies_with_budgets (t := 1) part ss legal
    (by simpa using fitN : 1*(T.image Prod.snd).card ≤ n)
    (by simpa using fitP : 1*(T.image Prod.fst).card ≤ p)
  rw [one_mul,count] at total
  exact mass.trans (Nat.mul_le_mul_left _ (total.symm.trans_le (top out so lo)))

end OnlineReachabilityPreservers.Joint
