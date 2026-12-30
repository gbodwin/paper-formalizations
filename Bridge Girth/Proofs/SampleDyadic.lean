import SampleVolume
set_option autoImplicit false
namespace Bridge.Clean.Sampling
variable {P V X : Type} {s : Rows P V} {ps : List P} {vs : List V} {E : Edge P V}
  {a b q r t : P} {x y z u v : V} {h n d : Nat}
open scoped Classical
open Dye Time.Nest
variable {Y : Type} {l : List X} {m : List Y} {L C K p n' : Nat}

variable {B j : Nat} {ws : List V} {rs : List P}

theorem separate (l : List X) (g : X → Nat) (P : X → Prop) :
    total l g=total (select l P) g + total (select l (fun x => ¬P x)) g := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    by_cases h : P x <;> simp [total,select,h] at ih ⊢ <;> omega

theorem trivialBound (small : ∀ r∈rs, (row s ws r).length≤j) :
    moment s rs ws≤rs.length*(j*j) := by
  rw [← Dye.const]
  exact mon fun _ i => Nat.mul_le_mul (small _ i) (small _ i)

theorem band (D : Board E s ps vs) (nd : ws.Nodup) (nr : rs.Nodup)
    (lo : 6≤j) (big : ∀ r∈rs, j≤(row s ws r).length)
    (cap : ∀ r∈rs, (row s ws r).length≤2*j) :
    j*moment s rs ws ≤ 6912*(ws.length*ws.length)+24*(j*j*ws.length) := by
  have b := Nat.mul_le_mul_left j (trivialBound cap)
  refine Nat.le_trans b ?_
  rcases triangle D nd nr lo big with u|u
  · have v := Nat.mul_le_mul_left (4*(j*j)) u
    rw [show j*(rs.length*(2*j*(2*j)))=4*(j*j)*(j*rs.length) by
      rw [show 4=2*2 by decide];ac_rfl]
    rw [show 4*(j*j)*(6*ws.length)=24*(j*j*ws.length) by
      rw [show 24=4*6 by decide];ac_rfl] at v
    omega
  have v := Nat.mul_le_mul_left 4 u
  rw [show j*(rs.length*(2*j*(2*j)))=4*(j^3*rs.length) by
    rw [show 4=2*2 by decide,Nat.pow_succ,Nat.pow_two];ac_rfl]
  omega

theorem dyadic {rs : List P} {j : Nat} (D : Board E s ps vs) (nd : ws.Nodup) (nr : rs.Nodup)
    (lo : 6≤j) (big : ∀ r∈rs, j≤(row s ws r).length)
    (cap : ∀ r∈rs, (row s ws r).length≤B) (margin : j≤2*B) :
    j*moment s rs ws + 24*(j*j*ws.length) ≤
      13824*(ws.length*ws.length)+48*(j*B*ws.length) := by
  by_cases small : B<j
  · have emp : rs=[] := by
      cases rs with
      | nil => rfl
      | cons a l =>
        have := big a (.head _)
        have := cap a (.head _)
        omega
    subst rs
    have e := Nat.mul_le_mul_right ws.length (Nat.mul_le_mul_left j margin)
    rw [Nat.mul_left_comm j 2, Nat.mul_assoc 2] at e
    rw [show moment s [] ws=0 by rfl,Nat.mul_zero]
    omega
  let pred := fun r => (row s ws r).length≤2*j
  let a := select rs pred
  let b := select rs (fun r => ¬pred r)
  have low := band (rs:=a) D nd (sub.nodup nr) lo (fun _ m => big _ (sel.mp m).1)
    (fun _ m => (sel.mp m).2)
  have high : ∀ r∈b, 2*j≤(row s ws r).length :=
    fun _ m => Nat.le_of_lt (Nat.lt_of_not_ge (sel.mp m).2)
  have up := dyadic (rs:=b) D nd (sub.nodup nr) (by omega : 6≤2*j) high
    (fun _ m => cap _ (sel.mp m).1) (by omega)
  have split : moment s rs ws=moment s a ws+moment s b ws := separate rs _ pred
  rw [split,Nat.mul_add]
  rw [show 2*j*(2*j)*ws.length=4*(j*j*ws.length) by
      rw [show 4=2*2 by decide];ac_rfl,
      Nat.mul_assoc 2,Nat.mul_assoc 2 j B,Nat.mul_assoc 2] at up
  omega
termination_by 2*B-j
decreasing_by omega
end Bridge.Clean.Sampling
