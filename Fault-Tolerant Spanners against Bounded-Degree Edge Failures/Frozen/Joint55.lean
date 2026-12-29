prelude
import Pack55
namespace Pack55
open JointCover Fabric Moving Coordinate
variable {A V : Type} [DecidableEq V] [DecidableEq A] {g : A → V × V} {D : List A} {G : List (V × V)}
  {W q B H h s C i : Nat}

open Select49
def lay (g : A → V × V) (G : List (V × V)) (N W B H q r : Nat) (D : List A) :=
  route g G (q*B*H) H (r*((N*W).log2+1)) D

theorem use {vs : List V} {N r : Nat}
    (hv : ∀ v, v ∈ vs) (num : vs.length=N)
    (nd : G.Nodup) (ex : Expands G W h s B) (pw : 0<W) (wide : 0<s*h)
    (pq : 0<q) (bound : N*(q*W)<2^(r*((N*W).log2+1)))
    (d : D.Nodup) (t : ∀ a ∈ D, AtMost id G h (g a)) (l : ∀ v, load g D v≤q*W) :
    Embeds g id D G (s*h) (r*q*fee N W B (s*h)) (lay g G N W B (s*h) q r D) := by
  rw [←num] at bound
  have m := valid nd ex pw wide d t (ports l) (Nat.lt_of_le_of_lt (supply_bound hv l) bound)
  rw [num] at m
  refine ⟨m.1,fun e => Nat.le_trans (m.2 e) ?_⟩
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))
  unfold bill
  rw [Nat.one_mul,Nat.one_mul]
  calc
    _ ≤ r*((N*W).log2+1)*(q*B*(s*h)+q*(s*h)) := Nat.mul_le_mul_left _
      (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ pq) _)
    _ = _ := by rw [Nat.mul_assoc q B,←Nat.mul_add];ac_rfl

theorem two {N W q : Nat} (pw : 0<W) (qn : q≤N) :
    N*(q*W)<2^(2*((N*W).log2+1)) := by
  rw [Nat.mul_comm 2,Nat.pow_mul]
  apply Nat.lt_of_le_of_lt _ (Nat.pow_lt_pow_left Nat.lt_log2_self (by decide))
  rw [Nat.pow_two]
  exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ pw) (Nat.mul_le_mul_right _ qn)
end Pack55
