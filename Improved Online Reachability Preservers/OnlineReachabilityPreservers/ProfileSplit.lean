import OnlineReachabilityPreservers.ProfileAlternative

/-! Select from each part for both complementary budgets. Use the
actual integer reservation size instead of rounding a grid point. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Profile
open Finset
variable {n p N P t M k : ℕ} {half : Bool}

theorem trim_both {E : Type*} (R : Finset E) (f : E → Fin N)
    {w : ℕ} (pos : 0 < N) (nx : n ≤ N) (rare : t*w ≤ N)
    (lo : N ≤ t*n) (hi : N ≤ t*(N-n)) :
    ∃ X ⊆ R, ∃ Y ⊆ R,
      (X.image f).card+w ≤ n ∧ (Y.image f).card+w ≤ N-n ∧
      t*R.card ≤ t*(X.card+Y.card)+2*R.card := by
  classical
  have pt : 0 < t := Nat.pos_of_mul_pos_right (pos.trans_le lo)
  have small := Nat.le_of_mul_le_mul_left (rare.trans lo) pt
  have small' := Nat.le_of_mul_le_mul_left (rare.trans hi) pt
  have space (a : ℕ) : a*(R.image f).card ≤ N*a := by
    rw [mul_comm a]
    exact Nat.mul_le_mul_right _ (by simpa using card_le_univ (R.image f))
  obtain ⟨X,xs,xc,xb⟩ := Joint.trim R f (show n-w ≤ N by omega) (space _)
  obtain ⟨Y,ys,yc,yb⟩ := Joint.trim R f (show N-n-w ≤ N by omega) (space _)
  refine ⟨X,xs,Y,ys,by omega,by omega,?_⟩
  have both : N*R.card ≤ N*(X.card+Y.card)+2*(w*R.card) := by
    have eq : N = n-w+(N-n-w)+2*w := by omega
    conv_lhs => lhs;rw [eq]
    rw [add_mul,add_mul,mul_assoc 2,mul_add]
    omega
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = t*(N*R.card) := by ring
    _ ≤ t*(N*(X.card+Y.card)+2*(w*R.card)) := Nat.mul_le_mul_left _ both
    _ = N*(t*(X.card+Y.card))+2*((t*w)*R.card) := by ring
    _ ≤ N*(t*(X.card+Y.card))+2*(N*R.card) := by gcongr
    _ = _ := by ring

theorem bounded {paths : Fin P → List (Fin N)} (X Y : Finset (Fin P × Fin N))
    (xs : X ⊆ pieceIncidences paths univ) (ys : Y ⊆ pieceIncidences paths univ)
    (xp : (X.image Prod.fst).card + (Y.image Prod.fst).card ≤ p)
    (xn : (X.image Prod.snd).card + (Y.image Prod.snd).card ≤ n)
    (dis : Disjoint X Y) (ss : ∀ a, (paths a).Nodup) (ok : localOrderAdmissible half k paths)
    (top : Bound half k n p M) : X.card+Y.card ≤ M := by
  have row : ((X ∪ Y).image Prod.fst).card ≤ p := by
    rw [image_union]
    exact (card_union_le ..).trans xp
  have col : ((X ∪ Y).image Prod.snd).card ≤ n := by
    rw [image_union]
    exact (card_union_le ..).trans xn
  obtain ⟨part,nd,legal,count⟩ := power_restrict_incidences paths ss ok (X ∪ Y) (union_subset xs ys)
  obtain ⟨out,so,lo,total⟩ := exists_disjoint_copies_with_budgets (t := 1) part nd legal
    (by simpa using col : 1*((X ∪ Y).image Prod.snd).card ≤ n)
    (by simpa using row : 1*((X ∪ Y).image Prod.fst).card ≤ p)
  rw [one_mul,count,card_union_of_disjoint dis] at total
  exact total.symm.trans_le (top out so lo)

end OnlineReachabilityPreservers.Profile
