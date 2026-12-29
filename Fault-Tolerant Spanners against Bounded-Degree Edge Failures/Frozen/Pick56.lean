prelude
import Split56
namespace Pure56
open JointCover Fabric Coordinate Moving Repair52 Prose51
variable {N h s k m p b T t W q D u x B r A : Nat} {G input K : Graph N}

variable {f : Nat}
def indexOf (n : Nat) (P : Nat → Prop) [DecidablePred P] :=
  ((List.range (n+1)).find? fun i => decide (P i)).getD 0

theorem exactIndex {n i : Nat} {P : Nat → Prop} [DecidablePred P]
    (le : i≤n) (hi : P i) (eq : ∀ j, P j → j=i) : indexOf n P=i := by
  unfold indexOf
  cases a : (List.range (n+1)).find? fun i => decide (P i) with
  | some j =>
    have c := List.find?_some a
    exact eq j (of_decide_eq_true c)
  | none =>
    have d := List.find?_eq_none.mp a i (List.mem_range.mpr (by omega))
    exact False.elim (d (decide_eq_true hi))

def level (N t P : Nat) := indexOf (L N)
  (fun i => i≤t ∧ P^(20*i)≤N ∧ (i=t ∨ N<P^(20*(i+1))))
def floorRoot (n base a : Nat) := indexOf n (fun i => i^a≤base ∧ base<(i+1)^a)

theorem exactLevel {P : Nat} (hn : 0<N) (z : Scale N t P u x) : level N t P=u := by
  have e := Transfer54.last_scale z
  apply exactIndex (z.digits hn) (And.intro z.le e)
  rintro j ⟨jt,a,b⟩
  have hp : 0<P := Nat.lt_of_lt_of_le (by decide) z.base
  rcases Nat.lt_trichotomy j u with v|v|v
  · have m := Nat.le_trans (Nat.pow_le_pow_right hp (Nat.mul_le_mul_left 20 v)) e.1
    rcases b with b|b
    · have := z.le;omega
    · exact False.elim (Nat.not_lt_of_le m b)
  · exact v
  · have m := Nat.le_trans (Nat.pow_le_pow_right hp (Nat.mul_le_mul_left 20 v)) a
    rcases z.stop with b|b
    · omega
    · exact False.elim (Nat.not_lt_of_le m b)

theorem exactRoot {n i a c : Nat} (le : i≤n) (lo : i^a≤c) (hi : c<(i+1)^a) :
    floorRoot n c a=i :=
  exactIndex le ⟨lo,hi⟩ (fun _ h => Transfer54.root_unique h.1 h.2 lo hi)

def U (N D t : Nat) := level N t (threshold N (loss N D) D)
def X (N u : Nat) := floorRoot N N (20*u)
def F (N u f : Nat) := floorRoot (N*N) (f^(2*u)*N) (2*u)

theorem selected (hn : 0<N) (pf : 1≤f) (fn : f≤N) (ht : 2≤t)
    (active : threshold N (loss N D) D ^ 40 ≤ N) :
    let u := U N D t
    let x := X N u
    let W := F N u f
    Scale N t (threshold N (loss N D) D) u x ∧
      W^(2*u) ≤ f^(2*u)*N ∧ f^(2*u)*N < (W+1)^(2*u) ∧
      f*x^10≤W ∧ W≤f*(x+1)^10 := by
  obtain ⟨u,x,z⟩ := schedule hn ht (Nat.le_trans (by decide) (terms _ _ _).1) active
  obtain ⟨w,l,r,a,b⟩ := chooseW z pf
  have wx := (weight z (goodLoss _ _) pf fn a b).2.1
  have xx : x≤N := Nat.le_trans (Nat.le_self_pow (by have := z.two;omega) _) z.low
  dsimp only [U,X,F]
  rw [exactLevel hn z,exactRoot xx z.low z.high,exactRoot wx l r]
  exact ⟨z,l,r,a,b⟩
end Pure56
