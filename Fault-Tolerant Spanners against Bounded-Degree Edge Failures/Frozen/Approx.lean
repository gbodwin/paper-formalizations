prelude
import Lattice
namespace Sharp
open LocalGraph JointCover TraceBound
variable {n : Nat}

def mul (c : Nat) (x : Vec n) : Vec n := fun i => (c : Int)*x i
def plusV (x y : Vec n) : Vec n := fun i => x i + y i
theorem scale_wt (c : Nat) (x : Vec n) : wt (mul c x) = c*c*wt x := by
  simp only [wt,mul,sq_mul,sq_nat,WalkMix.left]

theorem dyad (a : Nat) (ha : 0 < a) : ∃ p, 0 < p ∧ a ≤ p*p ∧ p*p ≤ 4*a := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases h : 0 < a
    · obtain ⟨p,hp,h₁,h₂⟩ := ih h
      by_cases he : a+1 ≤ p*p
      · exact ⟨p,hp,he,by omega⟩
      · refine ⟨2*p,by omega,?_,?_⟩ <;> rw [show 2*p*(2*p)=4*(p*p) by
          rw [show 4=2*2 by decide];ac_rfl] <;> omega
    · exact ⟨1,by decide,by omega,by omega⟩

theorem approx (hn : 0 < n) (x : Vec n) (hx : 0 < wt x) :
    ∃ p : Nat, ∃ z ∈ net n, ∃ r : Vec n,
     mul (64*n) x = plusV (mul p z) r ∧ p*p ≤ 4*(n*wt x) ∧
     wt r ≤ 4*(n*n*wt x) ∧ wt (mul p z) ≤ 65536*(n*n*wt x) := by
  obtain ⟨p,hp,h₁,h₂⟩ := dyad _ (Nat.mul_pos hn hx)
  let a := mul (64*n) x
  let z : Vec n := fun i => a i / (p : Int)
  let r : Vec n := fun i => a i % (p : Int)
  have eq : a = plusV (mul p z) r := by
    funext i; exact (Int.emod_add_mul_ediv _ _).symm.trans (Int.add_comm _ _)
  have hr : wt r ≤ n*(p*p) := by
    apply Nat.le_trans (mono (z := fun _ => p*p) (fun i _ => show sq (r i) ≤ p*p from ?_))
    · rw [mconst,LocalGraph.size];exact Nat.le_refl _
    · have := Int.emod_lt_of_pos (a i) (show (0 : Int) < p by omega)
      have := Int.emod_nonneg (a i) (show (p : Int) ≠ 0 by omega)
      unfold sq r;exact Nat.mul_le_mul (by omega) (by omega)
  have hr' : wt r ≤ 4*(n*n*wt x) := Nat.le_trans hr
    (Nat.le_trans (Nat.mul_le_mul_left n h₂) (Nat.le_of_eq (by ac_rfl)))
  have hz : wt (mul p z) ≤ 16384*(n*n*wt x) := by
    have h (i) : sq (mul p z i) ≤ 2*(sq (a i)+sq (r i)) := by
      have ht : mul p z i = a i + -(r i) := by
        have ht : a i = mul p z i + r i := congrFun eq i
        omega
      rw [ht];exact Nat.le_trans (triangle_sq _ _) (by simp [sq])
    apply Nat.le_trans (mono (xs := vs n) (fun i _ => h i))
    rw [WalkMix.left,mplus]
    change 2*(wt (mul (64*n) x) + wt r) ≤ _
    rw [scale_wt,show 64*n*(64*n)*wt x = 4096*(n*n*wt x) by
        rw [show 4096=64*64 by decide];ac_rfl];omega
  refine ⟨p,z,cover _ ?_,r,eq,h₂,hr',by omega⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hp hp)
  rw [← scale_wt]
  apply Nat.le_trans hz
  rw [show 16384*(n*n*wt x)=(n*wt x)*(16384*n) by ac_rfl]
  exact Nat.mul_le_mul_right _ h₁
end Sharp
