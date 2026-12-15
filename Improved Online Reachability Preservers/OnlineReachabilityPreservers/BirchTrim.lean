import OnlineReachabilityPreservers.BirchRectangle
import OnlineReachabilityPreservers.FrozenQuadraticTrimming

/-! Trim at the original widths before choosing any bridge deletions. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Birch
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [LinearOrder I] [LinearOrder V] {rows : I → List V}
open scoped Sigma.Lex
variable {n p M : ℕ}

theorem loss {x q : ℕ} (pos : 0 < q) (dense : q ≤ M)
    (le : 4*(4*M/q*q)*x ≤ M^2) : 12*x ≤ M := by
  have room : 3*M ≤ 4*M/q*q := by
    have := four_average_width_product pos (M := M)
    omega
  apply Nat.le_of_mul_le_mul_left _ (pos.trans_le dense)
  calc
    M * (12*x) = 4*(3*M)*x := by ring
    _ ≤ 4*(4*M/q*q)*x := by gcongr
    _ ≤ M^2 := le
    _ = M*M := sq _

theorem trim (paths : Fin p → List (Fin n)) (ss : ∀ i, (paths i).Nodup)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (mass : (∑ i, (paths i).length) = M) :
    let pieces := listRegularizedPaths paths (4*M/n) (4*M/p)
    ∃ A B, (A : Finset _).card ≤ n ∧ (B : Finset _).card ≤ p ∧
      5*M ≤ 6*(cells pieces A B).card := by
  let D := 4*M/n
  let L := 4*M/p
  let pieces := listRegularizedPaths paths D L
  let raw := fun i => (pieces i).toFinset
  have dv : 0 < D := (four_average_width hn dense).1
  have di : 0 < L := (four_average_width hp long).1
  have nd := listRegularizedPaths_simple paths ss D L
  have total : (∑ i, (raw i).card) = M := by
    rw [sum_congr rfl (fun i _ => List.toFinset_card_of_nodup (nd i))]
    exact (regularization_list_mass_caps paths ss D L dv di).1.trans mass
  obtain ⟨A,B,fa,ra,fb,rb⟩ := listRegularizedPaths_full_block_profiles paths ss dv di
  have va : M ≤ D*n := by
    have := four_average_width_product hn (M := M)
    unfold D
    omega
  have ib : M ≤ L*p := by
    have := four_average_width_product hp (M := M)
    unfold L
    omega
  obtain ⟨X,Y,x,y,nx,py,ret,cx,cy⟩ :=
    trim_width_supports raw A B dv di (fun v m => (fa v m).ge) (ra.trans (Fintype.card_fin n)).le
      (fun i m => (fb i m).ge.trans_eq (List.toFinset_card_of_nodup (nd i)).symm)
      (rb.trans (Fintype.card_fin p)).le (total.trans_le va) (total.trans_le ib)
  rw [total] at ret cx cy
  refine ⟨X,Y,nx,py,?_⟩
  rw [count]
  have arith (a b c : ℕ) (h : M ≤ a + (b+c)) (hx : 12*b ≤ M) (hy : 12*c ≤ M) : 5*M ≤ 6*a := by omega
  exact arith _ _ _ ret (loss hn dense cx) (loss hp long cy)

end OnlineReachabilityPreservers.Birch
