import CountRows
set_option autoImplicit false
namespace Bridge.Clean.Budget
open Wing.Option FiniteScope
open scoped Classical
variable {P V X Y : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
    {ps : List P} {vs : List V} {n p T k a b : Nat} {o : Bool}
open Sampling
variable {l : List X} {j : Nat}

def Upper (n p T : Nat) :=
  (T≤64*p ∨ T^2≤128^2*(p*(64*n^2))) ∧
  (T≤128*n ∨ T^3≤128^3*(n^2*(32*p^3)))

theorem upper (hn : 0<n) (hp : 0<p) (f : Optimal false n p 2 T) : Upper n p T := by
  obtain ⟨S,g,u,_⟩ := lemma10_67 hn hp false 2
  have e : S=T := Nat.le_antisymm (f.2 _ g.1) (g.2 _ f.1)
  subst S
  obtain ⟨_,_,_,A,s,ps,vs,m,D,h,_,_,R,C⟩ := u
  change A=All at m
  subst A
  constructor
  · by_cases l : T≤64*p
    · exact .inl l
    obtain ⟨j,b,r⟩ := unitScale hp (by omega : 64*p≤T)
    obtain ⟨u,t⟩ := R.dense (by omega)
    have z := rowBound (j:=T/(64*p)) D h (fun a i => by
      have := (r _ (t a i).1 (t a i).2).1;omega)
    have bound := Nat.le_trans (Nat.mul_le_mul_right _ u) (by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.le_trans z (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left C.size.2 2))))
    right
    apply Nat.le_trans (Nat.pow_le_pow_left b 2)
    rw [Nat.mul_pow,Nat.mul_pow,Nat.pow_two p,Nat.mul_assoc p]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by rw [← Nat.mul_assoc] at bound;exact bound))
  by_cases l : T≤128*n
  · exact .inl l
  obtain ⟨j,b,r⟩ := unitScale hn (by omega : 64*n≤T)
  obtain ⟨u,t⟩ := C.dense (by omega)
  have z := colBound (j:=T/(64*n)) D h (fun a i => by
    have := (r _ (t a i).1 (t a i).2).1
    have : 2≤T/(64*n) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    omega)
  have bound : n*(T/(64*n))^3≤32*p^3 := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ u)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_trans z (Nat.pow_le_pow_left R.size.2 3))
  right
  apply Nat.le_trans (Nat.pow_le_pow_left b 3)
  rw [Nat.mul_pow,Nat.mul_pow,Nat.pow_succ n 2,Nat.mul_assoc (n^2)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ bound)

theorem theorem7 (bertrand : Quadratic.Bertrand) (hn : 0<n) (hp : 0<p)
    (f : Optimal false n p 2 a) (g : Optimal true n p 2 b) :
    a=b ∧ n+p≤2*a ∧ Upper n p a ∧ (n^2*p^3≤1728*a^3 ∨ n^2*p≤144*a^2) :=
  ⟨both f g,baseline hn hp f,upper hn hp f,Quadratic.theorem11 bertrand hn hp f⟩
end Bridge.Clean.Budget
