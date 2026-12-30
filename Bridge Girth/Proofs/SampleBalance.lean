import SampleAlternatives
set_option autoImplicit false
namespace Bridge.Clean.Sampling
variable {P V X : Type} {s : Rows P V} {ps : List P} {vs : List V} {E : Edge P V}
  {a b q r t : P} {x y z u v : V} {h n d : Nat}
open scoped Classical
open Dye Time.Nest
variable {Y : Type} {l : List X} {m : List Y} {L C K p n' : Nat}

variable {H j : Nat}

def A := 1024*110600
def B := 1024*384*256^3*2
def F := A^3*(8*(256*256*2)^2)^2
def G := (2048^5)+(A*36)^3+F*(2048+F)

theorem single {x y b : Nat} (hb : 0<b)
    (e : x^b≤C*y^b) (pc : 0<C) : x≤C*y :=
  (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hb)).mp (Nat.le_trans e
    (by rw [Nat.mul_pow];exact Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right pc hb)))

theorem medium (pp : 0<p) (ll : 0<L) (dd : 0<d) (hh : 0<H)
    (alt : p*j^3≤8*(256*L*(256*d*(H+1)))^2)
    (main : H*L^3*d^4 ≤ A*(p^2*j^2)) : L^5*d^8≤F*p^4*H := by
  have upper : p*j^3≤8*(256*256*2)^2*(L*d*H)^2 := by
    apply Nat.le_trans alt
    rw [Nat.mul_assoc 8,← Nat.mul_pow]
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    apply Nat.le_trans (Nat.mul_le_mul_left (256*L) (Nat.mul_le_mul_left (256*d)
      (by omega : H+1≤2*H)))
    exact Nat.le_of_eq (by ac_rfl)
  have lower := Nat.mul_le_mul_left (p^2) (Nat.pow_le_pow_left main 3)
  have high := Nat.mul_le_mul_left (A^3*p^6) (Nat.pow_le_pow_left upper 2)
  have bridge : p^2*(A*(p^2*j^2))^3=A^3*p^6*(p*j^3)^2 := by
    simp only [Nat.mul_pow,← Nat.pow_mul]
    ac_rfl
  rw [bridge] at lower
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos pp (n:=2))
    (Nat.pow_pos hh (n:=3))) (Nat.mul_pos (Nat.pow_pos ll (n:=4)) (Nat.pow_pos dd (n:=4))))
  have eq : p^2*H^3*(L^4*d^4)*(L^5*d^8)=p^2*(H*L^3*d^4)^3 := by
    simp only [Nat.mul_pow,← Nat.pow_mul]
    rw [show 3*3=4+5 by decide,show 4*3=4+8 by decide,Nat.pow_add,Nat.pow_add];ac_rfl
  rw [eq]
  apply Nat.le_trans (Nat.le_trans lower high)
  unfold F
  apply Nat.le_of_eq
  rw [Nat.mul_pow (8*_)]
  rw [← Nat.pow_mul,show 2*2=4 by decide,Nat.mul_pow (L*d),Nat.mul_pow L,
    show 6=2+4 by decide,Nat.pow_add p,show H^4=H^3*H by rw [Nat.pow_succ]]
  ac_rfl

theorem combine (pp : 0<p) (ll : 0<L) (dd : 0<d) (hh : 0<H)
    (base : L*d^2*(H-1)≤2048*p)
    (alt : j=6 ∨ p*j^3≤8*(256*L*(256*d*(H+1)))^2)
    (main : H*L^3*d^4 ≤ A*(p^2*j^2)) : L^6*d^10≤G*p^5 := by
  rcases alt with rfl|alt
  · have z : L^3*d^4≤A*36*p^2 := by
      apply Nat.le_trans (Nat.le_mul_of_pos_left _ hh)
      rw [← Nat.mul_assoc H]
      exact Nat.le_trans main (Nat.le_of_eq (by rw [show 6^2=36 by decide];ac_rfl))
    have y : d^2≤A*36*p :=
      single (by decide : 0<2) (Nat.le_trans
        (show (d^2)^2≤L^3*d^4 by rw [← Nat.pow_mul];exact Nat.le_mul_of_pos_left _ (Nat.pow_pos ll))
        z) (by decide)
    have k := Nat.mul_le_mul (Nat.pow_le_pow_left z 2) y
    rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_assoc (L^_),← Nat.pow_add,
      Nat.mul_pow (A*36),← Nat.pow_mul] at k
    have c : (A*36)^3≤G := by unfold G;omega
    apply Nat.le_trans k
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ c)
    apply Nat.le_of_eq
    rw [Nat.pow_succ (A*36) 2,Nat.pow_succ p 4]
    ac_rfl
  have z := medium pp ll dd hh alt main
  have y : L*d^2*H ≤ (2048+F)*p := by
    rw [Nat.add_mul]
    by_cases k : H=1
    · subst H
      rw [Nat.mul_one] at *
      have j := Nat.mul_le_mul_right (d^8) (Nat.pow_le_pow_right ll (by decide : 4≤5))
      have v : (L*d^2)^4 ≤ F*p^4 := by
        rw [Nat.mul_pow,← Nat.pow_mul]
        exact Nat.le_trans j z
      have := single (by decide : 0<4) v (by decide)
      omega
    have t := Nat.mul_le_mul_left (L*d^2) (by omega : H≤2*(H-1))
    rw [Nat.mul_left_comm] at t
    have := Nat.mul_le_mul_right p (by decide : 2048≤F)
    omega
  apply Nat.le_of_mul_le_mul_right _ hh
  have u := Nat.mul_le_mul z y
  rw [show L^6=L^5*L by rw [Nat.pow_succ],show d^10=d^8*d^2 by rw [← Nat.pow_add]]
  apply Nat.le_trans (Nat.le_of_eq (by ac_rfl : L^5*L*(d^8*d^2)*H=L^5*d^8*(L*d^2*H)))
  apply Nat.le_trans u
  have g : F*(2048+F)≤G := by unfold G;omega
  apply Nat.le_trans _ (Nat.mul_le_mul_right H (Nat.mul_le_mul_right _ g))
  rw [Nat.pow_succ p 4];exact Nat.le_of_eq (by ac_rfl)
end Bridge.Clean.Sampling
