prelude
import Contraction
namespace WalkMix
open LocalGraph JointCover Fabric
variable {n B d D Q t : Nat} {f : State n} {X : Type}

theorem enumerate (l : List X) (w : X → Nat) : mass (vs l.length) (fun i => w (l.get i)) = mass l w := by
  have eq : (vs l.length).map l.get = l := by
    apply List.ext_getElem (by simp)
    intro i h _
    simp [vs,List.get_eq_getElem]
  rw [← mapMass,eq]

theorem first {k : Nat} (l : List X) (hk : k ≤ l.length) (w : X → Nat) :
    mass (vs k) (fun i => w (l[i.val]'(Nat.lt_of_lt_of_le i.isLt hk))) ≤ mass l w := by
  have h := enumerate (l.take k) w
  have e : (l.take k).length = k := by simp [Nat.min_eq_left hk]
  have eq : mass (vs k) (fun i => w (l[i.val]'(Nat.lt_of_lt_of_le i.isLt hk))) =
      mass (l.take k) w := by
    rw [← h]
    apply congrArg List.sum
    apply List.ext_getElem (by simp [e])
    intro i h₁ h₂
    simp [vs,List.getElem_finRange,List.get_eq_getElem]
  rw [eq]
  have hh := appMass (l.take k) (l.drop k) w
  rw [List.take_append_drop] at hh
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hh.symm)

def candidates (f : State n) (B t Q : Nat) (x y : V n) :=
  (List.range (Q*n)).flatMap fun _ => (paths f B t x).filter fun a => decide (a.1 = y)

theorem many (hm : ∀ x y, B^t ≤ arrivals f B y t x*(Q*n)) (x y : V n) :
    B^t ≤ (candidates f B t Q x y).length := by
  apply Nat.le_trans (hm x y)
  let l := (paths f B t x).filter fun a => decide (a.1 = y)
  rw [candidates,List.length_flatMap]
  change _ ≤ mass _ (fun _ => l.length)
  rw [mconst,List.length_range,Nat.mul_comm]
  apply Nat.mul_le_mul_left
  unfold l
  rw [← Nat.mul_one (List.filter _ _).length,← mconst,Moving.portion]
  exact mono fun a _ => by simp [hit]

def Enough (f : State n) (B t Q : Nat) := ∀ x y, B^t ≤ (candidates f B t Q x y).length
def leg (h : Enough f B t Q) (x : V n) (i : Ticket n (B^t)) :=
  ((candidates f B t Q x i.1)[i.2.val]'(Nat.lt_of_lt_of_le i.2.isLt (h x i.1))).2

theorem routes (h : Enough f B t Q) (x : V n) (i : Ticket n (B^t)) :
    Connects id (graph f) t (x,i.1) (leg h x i) := by
  have hm := List.getElem_mem (Nat.lt_of_lt_of_le i.2.isLt (h x i.1))
  obtain ⟨_,_,ha⟩ := List.mem_flatMap.mp hm
  obtain ⟨ha,hb⟩ := List.mem_filter.mp ha
  have he := valid t x _ ha
  rw [of_decide_eq_true hb] at he
  exact he

theorem marginal (x : V n) (w : Entry n → Nat) :
    mass (vs n) (fun y => mass (candidates f B t Q x y) w) =
      (Q*n)*mass (paths f B t x) w := by
  simp only [candidates,mjoin,mconst,List.length_range,left,Moving.portion]
  rw [swapMass (vs n) (paths f B t x) (fun y a =>
    if decide (a.1 = y) then w a else 0)]
  apply congrArg (Q*n * ·)
  apply Host.list_congr
  intro a _
  simpa using diagonal a.1 (fun _ => w a)

theorem cost (h : Enough f B t Q) (x : V n) (e : E n) :
    mass (tickets n (B^t)) (fun i => mass (leg h x i) (hit e)) ≤
      (Q*n)*useCount f B e t x := by
  rw [tickets,mjoin,useCount,← marginal]
  apply mono
  intro y _
  rw [mapMass]
  exact first _ (h x y) (fun a => mass a.2 (hit e))

theorem table_cost (r : Regular f d D) (s : Scale f B) (h : Enough f B t Q) (e : E n) :
    mass (vs n) (fun x => mass (tickets n (B^t)) (fun i => mass (leg h x i) (hit e))) ≤
    (Q*n)*(B^t*(2*t)) / d := by
  apply (Nat.le_div_iff_mul_le r.pos).mpr
  apply Nat.le_trans (Nat.mul_le_mul_right _ (mono fun x _ => cost h x e))
  rw [left,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (physical_budget s r e t)
end WalkMix
