import Unlayered.RoundCounts
import Unlayered.Relabel
namespace Unlayered.Round
open Unlayered.Pairwise Finset
noncomputable section
namespace Setup
variable {P : Param} (R : Setup P) {n : ℕ} (hn : 4*R.ro ≤ n)

set_option exponentiation.threshold 600 in
theorem seventh :
    4*((4*R.d*R.ro)*(4*R.d*R.ro)*(P.w*P.h)) ≤ (10^14*P.c^80*R.d)^7 := by
  refine (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ P.area)).trans ?_
  rw [R.L,d,ro,T]
  calc
    _ = (768*1400000000000^6*1073741824^2)*P.c^534*R.s^14 := by ring
    _ ≤ 10^98*P.c^560*R.s^14 := Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (by decide) (Nat.pow_le_pow_right P.cp (by decide)))
    _ = _ := by ring

theorem hard {b : ℕ} (hb : 256*b < P.c) :
    ∃ k ≥ R.d, ∃ G : Graph k, k ≤ (10^14*P.c^80*R.d)^7 ∧ Hard G univ b R.d := by
  let n := 4*R.d*R.ro
  have hn : 4*R.ro ≤ n := Nat.mul_le_mul_right R.ro (Nat.le_mul_of_pos_right _ R.dp)
  let C := R.config hn
  obtain ⟨G,Q,_,hh⟩ := hard_relabel C.product C.demands b R.d (R.gap hn hb le_rfl)
  have ht : R.d ≤ n := (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans
    (Nat.le_mul_of_pos_right _ R.rp)
  obtain ⟨hl,hu⟩ := R.node_bounds hn
  have hl' : R.d ≤ Fintype.card C.Node :=
    ht.trans ((Nat.le_mul_of_pos_right _ (R.dp.trans_le ht)).trans hl)
  refine ⟨_,hl',G,hu.trans R.seventh,?_⟩
  intro H hH h
  obtain ⟨p,_,hr,hg⟩ := hh H hH h
  exact ⟨p,mem_univ _,hr,hg⟩

def factor := max (4*(P.w*P.h)) ((R.ro*(P.c*P.β))^2)

theorem demand_bounds :
    n ≤ (R.config hn).demands.card ∧
    (R.config hn).demands.card ≤ (R.ro * (P.c*P.β))*n := by
  rw [R.pairs hn]
  constructor
  · have h := Nat.mul_div_cancel' R.re
    have h' := R.rp
    exact (Nat.le_mul_of_pos_left n (show 0 < R.ro/2 by omega)).trans
      (Nat.le_mul_of_pos_right _ (Nat.mul_pos P.cp P.bp))
  · rw [mul_right_comm R.ro]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.div_le_self ..))

theorem root_bounds :
    Fintype.card (R.config hn).Node ≤ R.factor*(R.config hn).demands.card^2 ∧
    (R.config hn).demands.card^2 ≤ R.factor*Fintype.card (R.config hn).Node := by
  obtain ⟨hl,hu⟩ := R.node_bounds hn
  obtain ⟨hl',hu'⟩ := R.demand_bounds hn
  constructor
  · refine hu.trans ?_
    rw [mul_comm (n*n),← mul_assoc,← sq]
    exact Nat.mul_le_mul (le_max_left ..) (Nat.pow_le_pow_left hl' 2)
  · refine (Nat.pow_le_pow_left hu' 2).trans ?_
    rw [mul_pow,sq n]
    exact Nat.mul_le_mul (le_max_right ..) hl

theorem witness {b : ℕ} (hb : 256*b < P.c) (ht : b ≤ R.d) (N : ℕ) :
    ∃ k ≥ N, ∃ (G : Graph k) (Q : Finset (Fin k × Fin k)),
      k ≤ R.factor*Q.card^2 ∧ Q.card^2 ≤ R.factor*k ∧ Hard G Q b b := by
  let n := 2*(4*R.ro + 4*R.d*R.ro + N + 1)
  have hn : 4*R.ro ≤ n := by unfold n; omega
  have hnt : 4*R.d*R.ro ≤ n := by unfold n; omega
  let C := R.config hn
  obtain ⟨G,Q,hQ,hg⟩ := hard_relabel C.product C.demands b b (by
    intro H hH hs
    obtain ⟨p,hp,hr,hg⟩ := R.gap hn hb hnt H hH hs
    exact ⟨p,hp,hr,(add_le_add_right (ENat.natCast_le_natCast.mpr ht) _).trans hg⟩)
  have hn' : N ≤ Fintype.card C.Node := (show N ≤ n by unfold n; omega).trans
    ((Nat.le_mul_of_pos_right _ (show 0 < n by unfold n; omega)).trans (R.node_bounds hn).1)
  obtain ⟨hl,hu⟩ := R.root_bounds hn
  exact ⟨_,hn',G,Q,by rw [hQ]; exact hl,by rw [hQ]; exact hu,hg⟩

end Setup

theorem parameters (b : ℕ) (hb : 1 ≤ b) (N : ℕ) :
    ∃ (P : Param) (R : Setup P), P.c = 16384*b ∧ N ≤ R.d := by
  let c := 16384*b
  let s := (c^102).factorial*(N+1)
  have hs : N+1 ≤ s := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  have hp : 0 < s := by omega
  have hc : 10000 ≤ c := by unfold c; omega
  have cp : 0 < c := by omega
  have hd : (c^102).factorial ∣ s := dvd_mul_right ..
  let P : Param := ⟨c,by omega,by unfold c;omega,c^17*s^2,by positivity,
    dvd_mul_of_dvd_right (dvd_pow hd (by decide : 2 ≠ 0)) _⟩
  exact ⟨P,⟨s,hp,hc,rfl⟩,rfl,(show N ≤ s by omega).trans
    (show s ≤ s^2 by rw [sq]; exact Nat.le_mul_of_pos_right _ hp)⟩

theorem theorem5 : Theorem5 := by
  refine ⟨10^14*16384^80,1,?_⟩
  intro b hb N
  obtain ⟨P,R,hc,hn⟩ := parameters b hb N
  obtain ⟨k,hk,G,hg,hh⟩ := R.hard (show 256*b < P.c by omega)
  refine ⟨k,hn.trans hk,G,R.d,?_,hh⟩
  rw [hc,mul_pow 16384 b,← mul_assoc] at hg
  exact hg

theorem theorem6 : Theorem6 := by
  refine ⟨1,?_⟩
  intro b hb
  obtain ⟨P,R,hc,hn⟩ := parameters b hb b
  exact ⟨R.factor,R.witness (show 256*b < P.c by omega) hn⟩

theorem theorem2 : Theorem2 := two_of_five theorem5
theorem theorem4 : Theorem4 := four_of_six theorem6
end
end Unlayered.Round
