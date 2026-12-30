import Stamp58
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


variable {E : V → V → Prop} {q : Query F J} {i j m n : ℕ}
  [Inhabited V] (S : Setup F J P t h d E q)

variable {R : V → ℕ} (D₀ : Dial E (P.left q.a) (P.right q.b) d R)
include S D₀ in
theorem stampWire {e : Bridge F J} (a : aboard F J P t d E q (beginAt F J P t e))
    (b : aboard F J P t d E q (endAt F J P t e)) (k : j≤t) :
    stamp F J t d R (wire F J P t e j)=rowNo F J e*(t+d)+j := by
  obtain ⟨hi,_,x,y⟩ := standard F J P S a b
  obtain ⟨r,s⟩ := gateTime F J P (t:=t) hi D₀
  unfold wire
  split
  · subst j
    rw [x,stampPut F J _ hi.le,r,add_zero]
  split
  · rename_i u v
    change _+(j-1+1)=_
    rw [Nat.sub_add_cancel (by omega)]
  rw [y,stampPut F J _ hi,s,show j=t by omega]

include S D₀ in
theorem allTimes {z} (w : Trace (track F J P t E) (start F J t q.x)
    (last F J t (request F J q).2) (cost l t d) j z) : stamp F J t d R z=j := by
  have edge {x y} (k : Piece F J P t (fun _ _ => E) x y)
      (a : aboard F J P t d E q x) (b : aboard F J P t d E q y) :
      near (stamp F J t d R x) (stamp F J t d R y) := by
    cases k with
    | inner h g e =>
      rw [stampPut F J _ g.le,stampPut F J _ g.le]
      exact layers h g (D₀.2.2.2 _ _ e)
    | @part e i h =>
      obtain ⟨m,n⟩ := both F J P S h.le a (Or.inr b) (Or.inl h)
      rw [stampWire F J P S D₀ m n h.le,stampWire F J P S D₀ m n h]
      unfold near;omega
  apply timed w
  · simp [start,stamp,raw,layer]
  · simp [last,stamp,raw,layer,cost]
  rintro x y (k|k) a b
  · exact edge k a b
  exact (edge k b a).symm

def arrival (t d i : ℕ) := i*t+(i-1)*d
theorem depart (p : 0 < i) : arrival t d i+d=i*(t+d) := by
  unfold arrival
  rw [mul_add,add_assoc,← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel p]

def Here (F J : Alphabet l) (P : Unequal.Ports F J V) (t d : ℕ) (E : V → V → Prop)
    (q : Query F J) (j : ℕ) (z : Expanded F J t V) :=
  Trace (track F J P t E) (start F J t q.x) (last F J t (request F J q).2) (cost l t d) j z

include S in
theorem cellTrace {x u} (pos : 0 < i) (lim : i<2*l)
    (w : Here F J P t d E q j (put F J t i x u)) :
    x=site F J q i ∧ arrival t d i≤j ∧ j≤ i*(t+d) ∧
      Trace E (P.left q.a) (P.right q.b) d
        (if i%2=0 then i*(t+d)-j else j-arrival t d i) u := by
  have c := canonicalPut F J P S lim.le ⟨_,w⟩
  have a (R) (z : Dial E (P.left q.a) (P.right q.b) d R) :
      arrival t d i+(if i%2=0 then d-R u else R u)=j := by
    have m := allTimes F J P S z w
    rw [stampPut F J _ lim.le,layer,ite_eq_left (And.intro pos lim)] at m
    exact m
  have b := depart (t:=t) (d:=d) pos
  obtain ⟨T,e,_⟩ := far S.sym S.long
  have m := a T e
  have k := e.2.2.1 u
  refine ⟨c,by split at m <;> omega,by split at m <;> omega,?_⟩
  apply determined S.sym S.long S.safe S.hd
  intro T f
  have h := a T f
  have v := f.2.2.1 u
  split_ifs at h ⊢ <;> omega

end Tower
end
