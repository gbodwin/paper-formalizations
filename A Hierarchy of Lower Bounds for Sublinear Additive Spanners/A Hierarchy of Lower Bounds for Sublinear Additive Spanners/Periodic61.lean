import Modular21
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
set_option autoImplicit false
namespace Periodic61
open Modular21
variable {k l t z : ℕ}

def ticks (t : ℕ) (i : Fin k) := (t+(k-1-i.val))/k

theorem zero (i : Fin k) : ticks 0 i = 0 := Nat.div_eq_of_lt (by omega)
theorem total (i : Fin k) : ticks (k*l) i = l := by
  unfold ticks
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt i.isLt), Nat.div_eq_of_lt (by omega),zero_add]

theorem rise (t : ℕ) (i : Fin k) :
    ticks (t+1) i = ticks t i + if t%k=i.val then 1 else 0 := by
  unfold ticks
  rw [show t+1+(k-1-i.val)=t+(k-1-i.val)+1 by omega,Nat.succ_div]
  have e : k ∣ t+(k-1-i.val)+1 ↔ t%k=i.val := by
    rw [Nat.dvd_iff_mod_eq_zero,show t+(k-1-i.val)+1=t+(k-i.val) by omega]
    have h := Nat.mod_lt t (Nat.zero_lt_of_lt i.isLt)
    rw [← Nat.mod_add_div t k, Nat.add_right_comm (t%k) (k*(t/k)) (k-i.val),
      Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_mod]
    by_cases s : t%k+(k-i.val)<k
    · rw [Nat.mod_eq_of_lt s];omega
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [e]

theorem mono (h : t ≤ z) (i : Fin k) : ticks t i ≤ ticks z i :=
  Nat.div_le_div_right (Nat.add_le_add_right h _)

theorem window (h : t+k ≤ z) (i : Fin k) : ticks t i < ticks z i := by
  have g := mono h i
  unfold ticks at *
  rwa [Nat.add_right_comm t k _,Nat.add_div_right _ (Nat.zero_lt_of_lt i.isLt)] at g

variable (F : Alphabet l)
abbrev Vertex (k : ℕ) := Fin (k*l+1) × (Fin k → Fin F.modulus)
abbrev Label := {a : Fin (F.modulus+1) // F.letter a.val}
abbrev Query (k : ℕ) := (Fin k → Fin F.modulus) × (Fin k → Label F)

def edge (u v : Vertex F k) :=
  v.1.val=u.1.val+1 ∧ ∀ i : Fin k,
    if u.1.val%k=i.val then ∃ a, F.letter a ∧ (v.2 i).val=((u.2 i).val+a)%F.modulus
    else v.2 i=u.2 i

inductive Way {X : Type} (E : X → X → Prop) : X → X → ℕ → Prop
  | nil (x : X) : Way E x x 0
  | arc {x y : X} : E x y → Way E x y 1
  | join {x y z : X} {i j : ℕ} : Way E x y i → Way E y z j → Way E x z (i+j)

def reach {X : Type} (E : X → X → Prop) (x y : X) := ∃ n, Way E x y n

def point (q : Query F k) (t : ℕ) : Vertex F k :=
  (⟨min t (k*l),by omega⟩,fun i =>
    ⟨F.pos (q.1 i) (q.2 i).val (ticks t i),Nat.mod_lt _ (by have := (q.1 i).isLt;omega)⟩)

theorem next (q : Query F k) (h : t<k*l) : edge F (point F q t) (point F q (t+1)) := by
  unfold point edge
  simp only [min_eq_left h.le,min_eq_left (show t+1 ≤ k*l from h),true_and]
  intro i
  by_cases g : t%k=i.val
  · simp only [ite_eq_left g]
    refine ⟨_,(q.2 i).property,?_⟩
    rw [rise,ite_eq_left g]
    unfold Alphabet.pos
    rw [Nat.succ_mul,← Nat.add_assoc,Nat.mod_add_mod]
  simp only [ite_eq_right g,rise,add_zero]

theorem route (q : Query F k) (h : t ≤ k*l) :
    Way (edge F) (point F q 0) (point F q t) t := by
  induction t with
  | zero => exact .nil _
  | succ t ih => exact .join (ih (by omega)) (.arc (next F _ h))

variable {u v : Vertex F k}

theorem project (p : Way (edge F) u v t) :
    v.1.val=u.1.val+t ∧ ∀ i, F.Move (ticks u.1 i) (u.2 i) (ticks v.1 i) (v.2 i) := by
  induction p with
  | nil => exact ⟨rfl,fun _ => F.stay ..⟩
  | @arc x y e =>
    refine ⟨e.1,fun i => ?_⟩
    rw [e.1,rise]
    have b := e.2 i
    by_cases h : x.1.val%k=i.val
    · rw [ite_eq_left h] at b ⊢
      obtain ⟨a,g,w⟩ := b
      rw [w]
      exact F.step _ _ g
    rw [ite_eq_right h] at b ⊢
    rw [b,add_zero]
    exact F.stay ..
  | join _ _ ih jh => exact ⟨by have := ih.1;have := jh.1;omega,
      fun i => F.join (ih.2 i) (jh.2 i)⟩

theorem unique (hl : 2 ≤ l) (q : Query F k)
    (h : reach (edge F) (point F q 0) u) (g : reach (edge F) u (point F q (k*l))) :
    u = point F q u.1 := by
  obtain ⟨a,p⟩ := h
  obtain ⟨b,r⟩ := g
  refine Prod.ext (Fin.ext (by simp [point,min_eq_left (show u.1.val ≤ k*l by omega)])) ?_
  funext i
  have s := (project F p).2 i
  have e := (project F r).2 i
  simp only [point,Nat.zero_min,zero] at s
  simp only [point,min_self,total] at e
  rw [show F.pos (q.1 i) (q.2 i).val 0=(q.1 i).val by
    simp [Alphabet.pos,Nat.mod_eq_of_lt (q.1 i).isLt]] at s
  exact Fin.ext (F.through (by omega) (q.2 i).property s e (u.2 i).isLt).2
end Periodic61
