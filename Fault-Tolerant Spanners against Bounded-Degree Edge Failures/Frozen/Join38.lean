prelude
import BinaryLaw
import Exact37

namespace Branch38
open JointCover Sample Fabric
variable {X Y : Type} {l : List X} {P : X → Prop} {Q : Y → Prop}
    {D a b : Nat} {next : X → List Y}

def risk (l : List X) (P : X → Prop) (a D : Nat) :=
  0 < l.length ∧ count l (fun x => ¬ P x)*D ≤ l.length*a

def width (next : X → List Y) (l : List X) := (l.map fun x => (next x).length).prod

def repeatTo (d : Nat) (s : List Y) :=
  (List.range (d/s.length)).flatMap fun _ => s

def thenDraw (l : List X) (next : X → List Y) :=
  l.flatMap fun x => repeatTo (width next l) (next x)

theorem multiple (h : ∀ x ∈ l, 0 < (next x).length) :
    0 < width next l ∧ ∀ x ∈ l, (next x).length ∣ width next l := by
  induction l with
  | nil => simp [width]
  | cons y l ih =>
    obtain ⟨p,q⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    change 0 < (next y).length * width next l ∧
      ∀ x ∈ y::l, (next x).length ∣ (next y).length * width next l
    refine ⟨Nat.mul_pos (h _ (by simp)) p,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (q _ hx) _

theorem size {s : List Y} (hd : s.length ∣ D) : (repeatTo D s).length = D := by
  rw [repeatTo,List.length_flatMap]
  change mass _ (fun _ => s.length) = D
  rw [mconst,List.length_range,Nat.div_mul_cancel hd]

theorem tally {s : List Y} (hd : s.length ∣ D) (R : Y → Prop) :
    count (repeatTo D s) R * s.length = count s R * D := by
  rw [count,repeatTo,mjoin,mconst,List.length_range,Nat.mul_comm _ (mass s _),
    Nat.mul_assoc,Nat.div_mul_cancel hd]
  rfl

theorem joint (hp : risk l P a D)
    (live : ∀ x ∈ l, 0 < (next x).length)
    (ok : ∀ x ∈ l, P x → risk (next x) Q b D) :
    risk (thenDraw l next) Q (a+b) D := by
  obtain ⟨hw,h⟩ := multiple live
  let z := width next l
  have eq : (thenDraw l next).length = l.length*z := by
    rw [thenDraw,List.length_flatMap]
    change mass l (fun x => (repeatTo _ _).length) = _
    exact (Host.list_congr (g := fun _ => z) (fun x hx => size (h x hx))).trans (mconst _ _)
  refine ⟨by rw [eq];exact Nat.mul_pos hp.1 hw,?_⟩
  rw [eq,thenDraw,count,mjoin,← mscale]
  change mass l (fun x => count (repeatTo z (next x)) (fun y => ¬ Q y)*D) ≤ _
  apply Nat.le_trans (m := mass l (fun x => bit (¬ P x)*D*z + z*b))
  · apply mono
    intro x hx
    by_cases hh : P x
    · apply Nat.le_trans _ (Nat.le_add_left _ _)
      apply Nat.le_of_mul_le_mul_right _ (live x hx)
      rw [Nat.mul_right_comm,tally (h x hx),Nat.mul_right_comm]
      exact Nat.le_trans (Nat.mul_le_mul_right z (ok x hx hh).2) (Nat.le_of_eq (by ac_rfl))
    · rw [yes hh,Nat.one_mul]
      apply Nat.le_trans _ (Nat.le_add_right _ _)
      rw [Nat.mul_comm D]
      apply Nat.mul_le_mul_right
      conv => rhs; rw [show z = (repeatTo z (next x)).length from (size (h x hx)).symm,← Nat.mul_one (List.length _),← mconst]
      rw [count]
      apply mono
      intro y _
      by_cases hy : Q y <;> simp [hy]
  · rw [mplus,mscale,mscale,mconst,Nat.mul_add (l.length*z)]
    exact Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_right z hp.2) (Nat.le_of_eq (by ac_rfl)))
      (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm)

end Branch38
