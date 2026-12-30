import SampleBalance
set_option autoImplicit false
namespace Bridge.Clean.Sampling
variable {P V X : Type} {s : Rows P V} {ps : List P} {vs : List V} {E : Edge P V}
  {a b q r t : P} {x y z u v : V} {h n d : Nat}
open scoped Classical
open Dye Time.Nest
variable {Y : Type} {l : List X} {m : List Y} {L C K p n' : Nat}

theorem alternative (D : Board E s ps vs) (pp : 0<ps.length) (ll : 0<L) (dd : 0<d)
    (len : ∀ r∈ps, 2*L≤mass s Prod.fst r ∧ mass s Prod.fst r≤256*L)
    (deg : ∀ x∈vs, d+1≤mass s Prod.snd x ∧ mass s Prod.snd x≤256*d) :
    L^6*d^10≤G*ps.length^5 ∨ L*d^3≤B*ps.length := by
  let p := ps.length
  let H := 2048*p/(L*d^2)+1
  have pos := Nat.mul_pos ll (Nat.pow_pos dd (n:=2))
  have hh : 0<H := Nat.succ_pos _
  have base : L*d^2*(H-1)≤2048*p := Nat.mul_div_le _ _
  by_cases tall : L<H
  · have full := Nat.le_trans (Nat.mul_le_mul_left (L*d^2)
      (show L≤H-1 by omega)) base
    have le := Nat.pow_le_pow_left full 5
    rw [Nat.mul_pow,Nat.mul_pow L,← Nat.pow_mul,Nat.mul_right_comm,← Nat.pow_add,Nat.mul_pow 2048] at le
    have small := Nat.mul_le_mul_right (d^10) (Nat.pow_le_pow_right ll (by decide : 6≤5+5))
    have g : 2048^5≤G := by unfold G;omega
    left
    exact Nat.le_trans (Nat.le_trans small le) (Nat.mul_le_mul_right _ g)
  let k := (512*L-1)/H+1
  have fit : 2*(256*L)≤k*(H+1-1) := by
    have := Nat.lt_mul_div_succ (512*L-1) hh
    unfold k
    rw [Nat.add_sub_cancel,Nat.mul_comm _ H]
    omega
  have cap : k*H≤1024*L := by
    have := Nat.div_mul_le_self (512*L-1) H
    unfold k
    rw [Nat.succ_mul];omega
  have r := witnessMass D.data (fun _ i => (len _ i).1) (fun _ i => (deg _ i).1)
  obtain ⟨j,alt,bill⟩ := sampled D (by omega : 2≤H+1) pp
    (fun _ m => (len _ m).2) (fun _ m => (deg _ m).2) fit
  have cover : 2048*p<L*d^2*H := Nat.lt_mul_div_succ _ pos
  rcases payoff pp ll dd hh cover cap r bill with u|u
  · exact .inl (combine pp ll dd hh base alt u)
  exact .inr u

variable {T : Nat}

theorem unitScale (pp : 0<p) (dense : 64*p≤T) :
    let j := T/(64*p)
    0<j ∧ T≤128*(p*j) ∧ ∀ m, T≤32*(p*m) → p*m≤2*T → 2*j≤m ∧ m≤256*j := by
  have pg : 0<64*p := by omega
  let j := T/(64*p)
  have pos : 0<j := (Nat.le_div_iff_mul_le pg).mpr (by simpa using dense)
  have a : 64*p*j≤T := Nat.mul_div_le _ _
  have b : T<64*p*(j+1) := Nat.lt_mul_div_succ _ pg
  have c := Nat.le_mul_of_pos_right p pos
  rw [Nat.mul_succ,Nat.mul_assoc] at b
  rw [Nat.mul_assoc] at a
  change 0<j ∧ T≤128*(p*j) ∧ ∀ m, T≤32*(p*m) → p*m≤2*T → 2*j≤m ∧ m≤256*j
  refine ⟨pos,by omega,?_⟩
  intro m h k
  constructor
  · apply Nat.le_of_mul_le_mul_left _ pp
    rw [Nat.mul_left_comm];omega
  apply Nat.le_of_mul_le_mul_left _ pp
  rw [Nat.mul_left_comm];omega

def Result (n p T : Nat) :=
  T≤64*n ∨ T≤64*p ∨ T^4≤(128^4*B)*(n^3*p^2) ∨
  T^16≤(128^16*G)*(n^10*p^11)

theorem finish (left : T≤128*(p*L)) (right : T≤128*(n*d))
    (alt : L^6*d^10≤G*p^5 ∨ L*d^3≤B*p) : Result n p T := by
  right;right
  rcases alt with e|e
  · right
    have a := Nat.mul_le_mul (Nat.pow_le_pow_left left 6) (Nat.pow_le_pow_left right 10)
    rw [← Nat.pow_add] at a
    apply Nat.le_trans a
    have m := Nat.mul_le_mul_left (128^16*p^6*n^10) e
    simp only [Nat.mul_pow]
    rw [show (128:Nat)^16=128^6*128^10 from Nat.pow_add 128 6 10] at m ⊢
    rw [show p^11=p^6*p^5 from Nat.pow_add p 6 5]
    apply Nat.le_trans _ (Nat.le_trans m _)
    · exact Nat.le_of_eq (by ac_rfl)
    exact Nat.le_of_eq (by ac_rfl)
  left
  rw [Nat.pow_succ T 3]
  apply Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left right 3) left)
  have m := Nat.mul_le_mul_left (128^4*n^3*p) e
  simp only [Nat.mul_pow]
  rw [Nat.pow_succ 128 3] at m ⊢
  rw [Nat.pow_two p]
  apply Nat.le_trans _ (Nat.le_trans m _)
  · exact Nat.le_of_eq (by ac_rfl)
  exact Nat.le_of_eq (by ac_rfl)
end Bridge.Clean.Sampling
