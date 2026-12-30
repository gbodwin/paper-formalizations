import UnequalGraph
set_option autoImplicit false
open Modular21 Periodic61
open scoped Classical
noncomputable section
namespace Unequal
variable {l t γ : ℕ} {S T V : Type} (F J : Alphabet l)

def atTime (x : Fin F.modulus) (a : Label F) (i : ℕ) : Fin F.modulus :=
  ⟨F.pos x.val a.val.val i,Nat.mod_lt _ (by have := x.isLt;omega)⟩

theorem zero (x : Fin F.modulus) (a : Label F) : atTime F x a 0=x := by
  apply Fin.ext
  simp [atTime,Alphabet.pos,Nat.mod_eq_of_lt x.isLt]

theorem advance (x : Fin F.modulus) (a : Label F) (i : ℕ) :
    atTime F x a (i+1) = plus F (atTime F x a i) a := by
  apply Fin.ext
  simp only [atTime,plus,Alphabet.pos,Nat.succ_mul,← Nat.add_assoc,Nat.mod_add_mod]

def finish (x : Site F J) (a : Label F) (b : Label J) (i : ℕ) :=
  (atTime F x.1 a i,atTime J x.2 b i)

variable (P : Ports F J V) (E : V → V → Prop) (x : Site F J) (a : Label F) (b : Label J)

def cost (t γ i : ℕ) := 2*i*t+(2*i-1)*γ

theorem run (ht : 0<t) (w : Way (fun u v => E u v ∨ E v u) (P.left a) (P.right b) γ)
    (i : ℕ) (h : i ≤ l) : Way (edge F J P E t) (.inl (false,x))
      (put F J t (2*i) (finish F J x a b i) (P.right b)) (cost t γ i) := by
  induction i with
  | zero =>
    rw [show finish F J x a b 0=x by simp [finish,zero],show cost t γ 0=0 by simp [cost]]
    exact .nil _
  | succ i ih =>
    let y := finish F J x a b i
    let z : Site F J := (plus F y.1 a,y.2)
    let j : Fin l := ⟨i,h⟩
    have start : Way (edge F J P E t) (.inl (false,x)) (put F J t (2*i) y (P.left a))
        (cost t γ i + (if i=0 then 0 else γ)) := by
      by_cases g : i=0
      · subst i
        rw [ite_eq_left rfl,Nat.add_zero]
        exact ih (by omega)
      rw [ite_eq_right g]
      exact .join (ih (by omega)) (lift F J P E (i:=2*i) (by omega) (by omega) w t y).2
    have p := travel F J P E (j,y,.inl a) ht
    have r := lift F J P E (i:=2*i+1) (by omega) (by omega) w t z
    have s := travel F J P E (j,z,.inr b) ht
    have e : finish F J x a b (i+1)=(z.1,plus J z.2 b) := by
      unfold finish;rw [advance,advance];rfl
    rw [e,show cost t γ (i+1) = cost t γ i + (if i=0 then 0 else γ)+t+γ+t by
      cases i <;> simp [cost,Nat.mul_succ,Nat.add_mul] <;> omega,show 2*(i+1)=2*i+1+1 by omega]
    exact .join (.join (.join start p) r.1) s

theorem full (hl : 2 ≤ l) (hg : 0<γ) (w : Way (fun u v => E u v ∨ E v u)
    (P.left a) (P.right b) γ) : Way (edge F J P E (γ*(2*l-1))) (.inl (false,x))
      (.inl (true,finish F J x a b l)) (γ*(2*l+1)*(2*l-1)) := by
  have g := run F J P E x a b (Nat.mul_pos hg (show 0<2*l-1 by omega)) w l le_rfl
  have f : cost (γ*(2*l-1)) γ l = γ*(2*l+1)*(2*l-1) := by
    unfold cost
    rw [Nat.mul_add γ,Nat.mul_one,Nat.add_mul, Nat.mul_left_comm,Nat.mul_comm (2*l-1) γ]
    ac_rfl
  rw [f] at g
  simpa [put,show 2*l≠0 by omega] using g
end Unequal
end
