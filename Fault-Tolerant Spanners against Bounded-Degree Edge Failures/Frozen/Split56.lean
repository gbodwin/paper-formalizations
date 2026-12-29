prelude
import Tune56
namespace Pure56
open JointCover Fabric Coordinate Moving Repair52 Prose51
variable {N h s k m p b T t W q D u x B r A : Nat} {G input K : Graph N}

variable {f : Nat}

theorem priceK (z : Scale N t (threshold N (loss N D) D) u x)
    (hn : 0<N) (up : W≤f*(x+1)^10) :
    D*u*N*W*root N (depth u)^3 ≤ N*f*(x+1)^20*(D*L N) := by
  have pu := z.two
  have e : root N (depth u)^3 ≤ (x+1)^10 := by
    apply (Nat.pow_le_pow_iff_left (by omega : 2*u≠0)).mp
    rw [←Nat.pow_mul (x+1),←Nat.mul_assoc,show 10*2=20 by decide]
    have a := Nat.mul_le_mul_right u pu
    rw [←Nat.pow_two] at a
    exact Nat.le_trans (Nat.pow_le_pow_right (Nat.pow_pos (Nat.two_pow_pos _)) a)
      (Nat.le_trans (root_cap hn) (Nat.le_of_lt z.high))
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left D (z.digits hn))) up) e)
  rw [show 20=10+10 by decide,Nat.pow_add]
  exact Nat.le_of_eq (by ac_rfl)

def config (z : Scale N t (threshold N (loss N D) D) u x)
    (hn : 0<N) (pd : 0<D) (pf : 1≤f) (fn : f≤N)
    (lw : f*x^10≤W) (up : W≤f*(x+1)^10) :
    Tune N W (D*u) (u^20) (loss N D) := by
  have ok : reserve N ≤ W := Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (terms N (loss N D) D).2.2.1
      (Nat.le_trans z.big (Nat.le_trans (Nat.le_self_pow (by decide : 10≠0) _)
        (Nat.le_trans (Nat.le_mul_of_pos_left _ pf) lw))))
  have info := weight z (goodLoss _ _) pf fn lw up
  exact tune hn z.two pd (z.digits hn) ok info.2.1 info.2.2.2.2

theorem decompose (z : Scale N t (threshold N (loss N D) D) u x)
    (hn : 0<N) (pd : 0<D) (pf : 1≤f) (fn : f≤N)
    (lw : f*x^10≤W) (up : W≤f*(x+1)^10)
    (nd : input.Nodup) (loop : ∀ e ∈ input, e.1≠e.2) :
    let a := config z hn pd pf fn lw up
    let c := splitGraph a input
    (root N (depth u)^3)^(u^2)≤N ∧ c.1.length≤D*u*N*W*root N (depth u)^3 ∧
      Pack55.cutOK input u W (loss N D) D f x (D*L N) c := by
  intro a c
  have ok : reserve N ≤ W := Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (terms N (loss N D) D).2.2.1
      (Nat.le_trans z.big (Nat.le_trans (Nat.le_self_pow (by decide : 10≠0) _)
        (Nat.le_trans (Nat.le_mul_of_pos_left _ pf) lw))))
  obtain ⟨split,len,sub,d,e⟩ := physical a nd
  have g : c.1.length ≤ D*u*N*W*root N (depth u)^3 :=
    Nat.le_trans len (boundPrice ok (z.digits hn))
  exact ⟨root_cap hn,g,Nat.le_trans g (priceK z hn up),split,d,
    fun j hj => loop _ (sub hj),e⟩
end Pure56
