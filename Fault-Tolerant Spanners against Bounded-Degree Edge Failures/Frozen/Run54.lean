prelude
import Price54
namespace Transfer54
open JointCover Prose51 Repair52 Branch38
variable {N t s D β f A ell b : Nat} {input : Graph N}

def depth (N D ell : Nat) := max 1 (dial D ell (L N))

def cheap (N D t f : Nat) := t=1 ∨ N≤f ∨ N<threshold N 1 D^40

def Uses (input : Graph N) (D t f : Nat) (law : List (Graph N)) :=
  (cheap N D t f ∧ law=[input]) ∨
  (¬cheap N D t f ∧ ∃ u x W, Scale N t (threshold N 1 D) u x ∧
    W^(2*u)≤f^(2*u)*N ∧ f^(2*u)*N<(W+1)^(2*u) ∧ law=Grow53.experiment input D u x W)

theorem implemented (hn : 0<N) (ht : 1≤t) (pf : 1≤f) (ch : mode D β)
    (nd : input.Nodup) (loop : ∀ e ∈ input, e.1≠e.2) :
    ∃ law, Uses input D t f law ∧
      risk law (Goal input f t D) ((N*N+1)*2) (N^3) := by
  rcases Grow53.finish hn ht pf ch nd loop with ⟨a,h⟩ | ⟨a,u,x,W,z,l,r,h,_⟩
  · exact ⟨_,.inl ⟨a,rfl⟩,Grow53.explicit_loss hn h⟩
  · exact ⟨_,.inr ⟨a,u,x,W,z,l,r,rfl⟩,Grow53.explicit_loss hn h⟩

theorem root_unique {x y k n : Nat} (lx : x^k≤n) (hx : n<(x+1)^k)
    (ly : y^k≤n) (hy : n<(y+1)^k) : x=y := by
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt fun h => Nat.not_le_of_lt hy (Nat.le_trans (Nat.pow_le_pow_left h _) lx)
  · exact Nat.le_of_not_gt fun h => Nat.not_le_of_lt hx (Nat.le_trans (Nat.pow_le_pow_left h _) ly)

theorem last_scale {u x P : Nat} (z : Scale N t P u x) :
    P^(20*u)≤N ∧ (u=t ∨ N<P^(20*(u+1))) :=
  ⟨Nat.le_trans (Nat.pow_le_pow_left z.big _) z.low,z.stop⟩

theorem scale_le {u x v y P : Nat} (a : Scale N t P u x) (b : Scale N t P v y) :
    u ≤ v := by
  rcases (last_scale b).2 with e|e
  · rw [e];exact a.le
  apply Nat.le_of_not_gt
  intro h
  have hp : 0<P := Nat.lt_of_lt_of_le (by decide) a.base
  exact Nat.not_le_of_lt e (Nat.le_trans
    (Nat.pow_le_pow_right hp (Nat.mul_le_mul_left _ h)) (last_scale a).1)

theorem unique {law other : List (Graph N)} (a : Uses input D t f law)
    (b : Uses input D t f other) : law=other := by
  rcases a with ⟨h,rfl⟩|⟨h,u,x,W,p,l,r,rfl⟩ <;>
    rcases b with ⟨k,rfl⟩|⟨k,v,y,U,z,c,d,rfl⟩
  · rfl
  · exact (k h).elim
  · exact (h k).elim
  · have e := Nat.le_antisymm (scale_le p z) (scale_le z p)
    subst v
    have a := root_unique p.low p.high z.low z.high
    have b := root_unique l r c d
    subst y;subst U;rfl
end Transfer54
