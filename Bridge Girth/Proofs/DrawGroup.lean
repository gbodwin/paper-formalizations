import DrawWindow
set_option autoImplicit false
namespace Bridge.Clean.Probability
open scoped Classical
open Dye
variable {W X Y : Type} {ws S : List W} {d t l n i : Nat}

theorem union {u : List X} (v : List Y) (P : Y → X → Prop) :
    count u (fun x => ∃ y∈v, P y x) ≤ total v (fun y => count u (P y)) := by
  rw [← flags]
  simp only [← flags]
  rw [swap v u (fun y x => flag (P y x))]
  apply mon
  intro x _
  by_cases h : ∃ y∈v, P y x
  · obtain ⟨y,i,e⟩ := h
    have b := Time.Trace.lower (g:=fun y => flag (P y x)) i
    simp only [flag,ite_eq_left e] at b
    exact Nat.le_trans (by unfold flag;split <;> omega : flag (∃ y∈v, P y x)≤1) b
  simp [flag,h]

def fails (S : List W) (t l : Nat) (v : List W) :=
  ∃ i∈List.range t, missed S (i*l) l v

theorem group (nd : ws.Nodup) (len : ws.length=d)
    (small : 16*S.length≤d) (room : 2*(t*l)≤d) (cost : d*t≤8^l) :
    d*count (draw ws (t*l)) (fails S t l) ≤ (draw ws (t*l)).length := by
  have h := union (u:=draw ws (t*l)) (List.range t) (fun i => missed S (i*l) l)
  have g : 8^l * total (List.range t) (fun i => count (draw ws (t*l)) (missed S (i*l) l)) ≤
      t*(draw ws (t*l)).length := by
    rw [← scale,number]
    apply Nat.le_trans _ (Nat.le_of_eq (by rw [Dye.const,List.length_range] :
      total (List.range t) (fun _ => casesN ws.length (t*l))=t*casesN ws.length (t*l)))
    apply mon
    intro i j
    apply window nd small (by omega)
    have z := Nat.mul_le_mul_right l (List.mem_range.mp j)
    rwa [Nat.succ_mul] at z
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<8) (n:=l))
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left d (Nat.le_trans (Nat.mul_le_mul_left _ h) g))
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ cost

def trials (pool : List X) : Nat → List (List X)
| 0 => [[]]
| n+1 => pool.flatMap (fun x => (trials pool n).map (x::·))

theorem population (pool : List X) (n : Nat) : (trials pool n).length=pool.length^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [trials,List.length_flatMap,ih,List.map_const',List.sum_replicate_nat,Nat.pow_succ']
end Bridge.Clean.Probability
