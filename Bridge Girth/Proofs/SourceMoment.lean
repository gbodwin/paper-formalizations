import SourceWitness
set_option autoImplicit false
namespace Bridge.Clean.Sampling
open scoped Classical
open Dye Time.Nest
variable {P V : Type} {s : Rows P V} {ps : List P} {vs : List V} {E : Edge P V}
    {L d H K p R M : Nat}

theorem absorb25 (pos : 0<H) (bill : R*R ≤ p*(p*K)*(R+2*M))
    (tall : 2048*p≤L*d^2*H) (bins : K*H≤1024*L)
    (many : p*((L*L)*(d*d))≤R) :
    (H+1)*(R*R)≤8192*(L*(p*p)*M) := by
  have small : 2*(p*(p*K))≤R := by
    apply Nat.le_of_mul_le_mul_right _ pos
    have e := Nat.mul_le_mul_left (2*p*p) bins
    have f := Nat.mul_le_mul_left (p*L) tall
    calc
      _ = 2*p*p*(K*H) := by ac_rfl
      _ ≤ 2*p*p*(1024*L) := e
      _ = p*L*(2048*p) := by rw [show 2048=2*1024 by decide];ac_rfl
      _ ≤ p*L*(L*d^2*H) := f
      _ = p*((L*L)*(d*d))*H := by rw [Nat.pow_two];ac_rfl
      _ ≤ R*H := Nat.mul_le_mul_right _ many
  have t := Nat.mul_le_mul_right R small
  rw [Nat.mul_assoc] at t
  rw [Nat.mul_add] at bill
  have r : R*R≤4*(p*(p*K)*M) := by
    rw [Nat.mul_left_comm (p*(p*K)) 2] at bill
    omega
  have v : (H+1)*K≤2048*L := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm H];have := Nat.le_mul_of_pos_right K pos;omega
  calc
    _ ≤ (H+1)*(4*(p*(p*K)*M)) := Nat.mul_le_mul_left _ r
    _ = (4*(p*p)*M)*((H+1)*K) := by ac_rfl
    _ ≤ (4*(p*p)*M)*(2048*L) := Nat.mul_le_mul_left _ v
    _ = _ := by rw [show 8192=4*2048 by decide];ac_rfl

theorem lemma25 (D : Board E s ps vs) (ll : 0<L) (pos : 0<H) (size : H≤256*L)
    (len : ∀ r∈ps, 2*L≤mass s Prod.fst r ∧ mass s Prod.fst r≤256*L)
    (deg : ∀ x∈vs, d+1≤mass s Prod.snd x ∧ mass s Prod.snd x≤256*d)
    (tall : 2048*ps.length≤L*d^2*H) :
    let R := (originalR s ps vs).length
    let M := total ps (fun r => moment s ps (sample s E vs (H+1) r))
    (H+1)*(R*R)≤(256^4*256^4)*(8192*(L*(ps.length*ps.length)*M)) := by
  let K := (512*L-1)/H+1
  have fit : 2*(256*L)≤K*(H+1-1) := by
    have := Nat.lt_mul_div_succ (512*L-1) pos
    unfold K
    rw [Nat.add_sub_cancel,Nat.mul_comm _ H]
    omega
  have bins : K*H≤1024*L := by
    have := Nat.div_mul_le_self (512*L-1) H
    unfold K
    rw [Nat.succ_mul];omega
  have l := compare23 D.data len deg
  have z := aggregate D (by omega : 2≤H+1) (fun _ i => (len _ i).2) fit
  have a := absorb25 pos z tall bins (witnessMass D.data (fun _ i => (len _ i).1)
    (fun _ i => (deg _ i).1))
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul l l))
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ a)
  exact Nat.le_of_eq (by ac_rfl)
end Bridge.Clean.Sampling
