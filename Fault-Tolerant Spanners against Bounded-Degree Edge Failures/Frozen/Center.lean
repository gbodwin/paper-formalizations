prelude
import SignedSum
namespace TraceBound
open JointCover Coins LocalGraph
variable {n b : Nat} {e : E n}

theorem signed_heads (hb : 0 < b) {F : State n → Int} (h : Away e F) :
    Z (samples n b) (fun f => if f e then F f else 0)*b = Z (samples n b) F := by
  let pos := fun f => (F f).toNat
  let neg := fun f => (-F f).toNat
  have hp := heads hb (pair e) (F := pos) (fun f g he => by simp [pos,h f g he])
  have hn := heads hb (pair e) (F := neg) (fun f g he => by simp [neg,h f g he])
  have he := congrArg Int.ofNat hp
  have hf := congrArg Int.ofNat hn
  change (↑(mass (samples n b) (fun f => if f e then pos f else 0)*b) : Int) =
    ↑(mass (samples n b) pos) at he
  change (↑(mass (samples n b) (fun f => if f e then neg f else 0)*b) : Int) =
    ↑(mass (samples n b) neg) at hf
  simp only [Int.natCast_mul,cast] at he hf
  have eq (f : State n) : (if f e then F f else 0) =
      (↑(if f e then pos f else 0) : Int) - ↑(if f e then neg f else 0) := by
    unfold pos neg; cases f e <;> simp <;> omega
  rw [congrZ (fun f _ => eq f), sub, Int.sub_mul, he, hf, ← sub]
  exact congrZ fun f _ => by unfold pos neg; omega

def entry (b : Nat) (f : State n) (e : E n) : Int :=
  if e.1 ≠ e.2 ∧ f e then (b : Int)-1 else -1
def prod (b : Nat) (f : State n) : List (E n) → Int
  | [] => 1
  | a :: l => entry b f a * prod b f l
def avg (b : Nat) (l : List (E n)) := Z (samples n b) (fun f => prod b f l)

theorem envelope (hb : 0 < b) (f : State n) (l : List (E n)) :
    (prod b f l).natAbs ≤ b^l.length := by
  induction l with
  | nil => simp [prod]
  | cons e l ih =>
    rw [prod,Int.natAbs_mul,List.length_cons,Nat.pow_succ,Nat.mul_comm (b^l.length)]
    exact Nat.mul_le_mul (by unfold entry; split <;> omega) ih

def dropEdge (e : E n) (l : List (E n)) := l.filter (fun a => decide (a ≠ e))
def freq (e : E n) (l : List (E n)) := mass l (hit e)

theorem separate (e : E n) (l : List (E n)) (f : State n) :
    prod b f l = entry b f e ^ freq e l * prod b f (dropEdge e l) ∧
    l.length = freq e l + (dropEdge e l).length := by
  unfold freq dropEdge
  induction l with
  | nil => simp [prod]
  | cons a l ih =>
    by_cases ha : a = e
    · subst a
      simp only [prod,List.filter_cons,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,
        ↓reduceIte,mcons,hit,List.length_cons,ih.1]
      simp only [Nat.add_comm 1,Int.pow_succ]
      exact ⟨by ac_rfl,by simp only [ne_eq] at ih; omega⟩
    · have hv : hit e a = 0 := by simp [hit,ha]
      simp only [prod,List.filter_cons,decide_eq_true_eq,ite_eq_left ha,mcons,hv,Nat.zero_add,
        List.length_cons,ih.1]
      exact ⟨by ac_rfl,by omega⟩

theorem avoids (b : Nat) (e : E n) (l : List (E n)) :
    Away e (fun f => prod b f (dropEdge e l)) := by
  intro f g he
  unfold dropEdge
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp at ih
    by_cases ha : a = e
    · simp [ha,ih]
    · simp [ha,prod,ih,entry,he a ha]
end TraceBound
