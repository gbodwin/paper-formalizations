import Corridor58
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


variable {E : V → V → Prop} {q : Query F J} {i j m n : ℕ}
  [Inhabited V] (S : Setup F J P t h d E q)

def stamp (t d : ℕ) (R : V → ℕ) : Expanded F J t V → ℕ
  | .inr (.inr (e,j)) => rowNo F J e*(t+d)+(j.val+1)
  | x => raw F J (fun i _ => layer l t d i R) t x

theorem stampPut (R : V → ℕ) (hi : i≤2*l) (x) (u : V) :
    stamp F J t d R (put F J t i x u) = layer l t d i R u := by
  unfold put
  split
  · rename_i g
    change layer l t d (i-1+1) R u=_
    rw [Nat.sub_add_cancel g.1]
  rename_i g
  change layer l t d (if decide (i≠0) then 2*l else 0) R default=_
  rw [show (if decide (i≠0) then 2*l else 0)=i by simp only [decide_eq_true_eq];split <;> omega]
  simp [layer,g]

include S in
theorem standard {e : Bridge F J} (a : aboard F J P t d E q (beginAt F J P t e))
    (b : aboard F J P t d E q (endAt F J P t e)) :
    ∃ hi : rowNo F J e<2*l, e=mainLine F J q _ hi ∧
      beginAt F J P t e=put F J t (rowNo F J e) (site F J q (rowNo F J e)) (target F J P q (rowNo F J e)) ∧
      endAt F J P t e=put F J t (rowNo F J e+1) (site F J q (rowNo F J e+1)) (target F J P q (rowNo F J e)) := by
  rcases e with ⟨i,x,u|u⟩
  · have v := canonicalPut F J P S (by omega : 2*i.val≤2*l) (x:=x) (u:=P.left u) a
    have w := canonicalPut F J P S (by omega : 2*i.val+1≤2*l) (x:=(plus F x.1 u,x.2)) (u:=P.left u) b
    have f : goes F J P (2*i.val) x (plus F x.1 u,x.2) (P.left u) := by
      rw [goes,ite_eq_left (show 2*i.val%2=0 by omega)];exact ⟨_,rfl,rfl⟩
    have z := (force F J P q S.hl (by omega) f (v.symm ▸ directed F J q (Nat.zero_le _)) w).2
    rw [target,ite_eq_left (show 2*i.val%2=0 by omega)] at z
    have hu := P.left.injective z
    simp only [rowNo,add_zero]
    refine ⟨by omega,?_,?_,?_⟩
    · simp [mainLine,show 2*i.val%2=0 by omega,show 2*i.val/2=i.val by omega,v,hu]
    · simp [beginAt,target,show 2*i.val%2=0 by omega,v,hu]
    · rw [hu] at w; simp only [endAt,target,ite_eq_left (show 2*i.val%2=0 by omega),w,hu]
  have v := canonicalPut F J P S (by omega : 2*i.val+1≤2*l) (x:=x) (u:=P.right u) a
  have w := canonicalPut F J P S (by omega : 2*i.val+1+1≤2*l) (x:=(x.1,plus J x.2 u)) (u:=P.right u) b
  have f : goes F J P (2*i.val+1) x (x.1,plus J x.2 u) (P.right u) := by
    rw [goes,ite_eq_right (show (2*i.val+1)%2≠0 by omega)];exact ⟨_,rfl,rfl⟩
  have z := (force F J P q S.hl (by omega) f (v.symm ▸ directed F J q (Nat.zero_le _)) w).2
  rw [target,ite_eq_right (show (2*i.val+1)%2≠0 by omega)] at z
  have hu := P.right.injective z
  simp only [rowNo]
  refine ⟨by omega,?_,?_,?_⟩
  · simp [mainLine,show (2*i.val+1)/2=i.val by omega,v,hu]
  · simp [beginAt,target,v,hu]
  · rw [hu] at w; simp only [endAt,target,ite_eq_right (show (2*i.val+1)%2≠0 by omega),w,hu]

omit [Inhabited V] in
theorem gateTime (hi : i<2*l) {R : V → ℕ} (y : Dial E (P.left q.a) (P.right q.b) d R) :
    layer l t d i R (target F J P q i)=i*(t+d) ∧
    layer l t d (i+1) R (target F J P q i)=i*(t+d)+t := by
  rw [steady hi (fun k => by rw [target,ite_eq_left k,y.1])
    (fun k => by rw [target,ite_eq_right k,y.2.1])]
  suffices z : layer l t d i R (target F J P q i)=i*(t+d) from ⟨z,by rw [z]⟩
  by_cases g : i=0
  · simp [g,layer]
  have e : (i-1)*d+d=i*d := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  rw [layer,ite_eq_left (show 0 < i ∧ i<2*l by omega),mul_add]
  unfold target
  split <;> simp [y.1,y.2.1,add_assoc,e]

end Tower
end
