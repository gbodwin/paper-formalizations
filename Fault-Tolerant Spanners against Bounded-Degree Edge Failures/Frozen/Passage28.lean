prelude
import Charges28
namespace Corridor
open JointCover Fabric Moving
variable {b L H W B : Nat}
variable {x y z : V b L} {D G : List (E b L)} {w : E b L → Nat}

def Travel (w : E b L → Nat) (x y : V b L) (r a : Nat) :=
  ∃ l, Trail id x y l ∧ (∀ e ∈ l, ValidArc graph e) ∧
      l.length ≤ r ∧ mass l w*b ≤ a

theorem two (p : 0<b) (cov : Covers graph G) (wc : Cut graph H w)
    (a : close x y) : Travel w x y 2 (toll G w x+toll G w y) := by
  have m := slice (x:=x) (k:=pos x) cov wc (by intro i;simp [close,node,pos])
  have n := slice (x:=y) (k:=pos x) cov wc (fun _ => ⟨a.2,a.1⟩)
  have h := Nat.add_le_add m n
  rw [←mplus] at h
  let T := toll G w x+toll G w y
  have d : T < (List.finRange b).length*(T/b+1) := by
    rw [List.length_finRange,Nat.mul_comm b]
    exact (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)
  obtain ⟨i,_,hi⟩ := small_choice (Nat.lt_of_le_of_lt h d)
  let v := @node b L (pos x) i
  have h1 : close x v := by simp [v,close,node,pos]
  have h2 : close y v := ⟨a.2,a.1⟩
  have ok (z : V b L) (c : close z v) : ValidArc graph (z,v) := by
    by_cases e : z=v
    · exact .inl e
    · exact .inr ⟨c,e⟩
  refine ⟨[(x,v),(y,v)],.join (.step (x,v)) (.flip (.step (y,v))),?_,Nat.le_refl _,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl)
    · exact ok _ h1
    · exact ok _ h2
  · rw [mcons,mcons,mnil,Nat.add_zero]
    exact (Nat.le_div_iff_mul_le p).mp (Nat.le_of_lt_succ hi)

theorem onward {r : Nat} (p : 0<b) (cov : Covers graph G) (wc : Cut graph H w)
    (d : (pos x).val ≤ (pos y).val+r+1 ∧ (pos y).val ≤ (pos x).val+r+1) :
    Travel w x y (2+2*r) (toll G w x+toll G w y+2*r*(mass G w*2/b)) := by
  induction r generalizing x with
  | zero => simpa using two p cov wc (x:=x) (y:=y) (by simpa [close] using d)
  | succ r ih =>
    let k : Fin 14 := if _ : (pos x).val < (pos y).val then ⟨(pos x).val+1,by omega⟩
      else ⟨(pos x).val-1,by omega⟩
    obtain ⟨v,hv,hh⟩ := cheap p G w k
    have c : close x v := by unfold close;rw [hv];unfold k;split <;> simp <;> omega
    have e : (pos v).val ≤ (pos y).val+r+1 ∧ (pos y).val ≤ (pos v).val+r+1 := by
      rw [hv];unfold k;split <;> simp <;> omega
    obtain ⟨l,u,a,n,f⟩ := two p cov wc c
    obtain ⟨t,o,g,m,z⟩ := ih e
    refine ⟨l++t,.join u o,fun x hm => (List.mem_append.mp hm).elim (a x) (g x),?_,?_⟩
    · rw [List.length_append];omega
    · rw [appMass,Nat.add_mul,Nat.mul_succ,Nat.add_mul];omega

def mark (x : V b L) : Nat := if x ∈ inner b L then 1 else 0
theorem ticket (p : 0<b) (cov : Covers graph G) (wc : Cut graph H w)
    (wide : 52 ≤ H) (n : Near graph (fun _ => 0) 12 (x,y)) :
    sep graph w H (x,y) * H * b ≤
      (toll G w x+toll G w y+(mark x+mark y)*(24*(mass G w*2/b)))*2 := by
  have ok : Travel w x y 26 (toll G w x+toll G w y+(mark x+mark y)*(24*(mass G w*2/b))) := by
    rcases dichotomy n with a|a
    · obtain ⟨l,u,v,m,z⟩ := two p cov wc a
      exact ⟨l,u,v,by omega,Nat.le_trans z (Nat.le_add_right _ _)⟩
    · obtain ⟨l,u,v,m,z⟩ := onward (x:=x) (y:=y) (r:=12) p cov wc (by omega)
      refine ⟨l,u,v,m,Nat.le_trans z (Nat.add_le_add_left ?_ _)⟩
      apply Nat.le_mul_of_pos_left
      rcases a with a|a <;> simp [mark,a] <;> omega
  obtain ⟨l,u,v,m,z⟩ := ok
  have t := separation (w:=w) (a:=(x,y)) (L:=26) wide u v m
  apply Nat.le_trans (Nat.mul_le_mul_right _ t)
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ z
end Corridor
