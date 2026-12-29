import Unlayered.Size
import Unlayered.Relabel

namespace Unlayered
open SimpleGraph Finset
namespace Pairwise.Param
variable (P : Param)

theorem hard {b s : ℕ} (hb : 256*b < P.c) (hs : P.t = s^2) :
    ∃ k ≥ P.t, ∃ G : Graph k, k ≤ (2^28*P.c^80*P.t)^7 ∧ Hard G univ b P.t := by
  let M := P.dense hs
  let n := 4*P.t*M.A
  have hn : 4*M.A ≤ n := Nat.mul_le_mul_right M.A (Nat.le_mul_of_pos_right _ P.pos)
  have he : 2 ∣ n := by unfold n; rw [mul_assoc]; omega
  let C := M.config hn
  obtain ⟨G,Q,_,hh⟩ := hard_relabel C.product C.demands b P.t (M.gap hn hb he le_rfl)
  have ht : P.t ≤ n := (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans
    (Nat.le_mul_of_pos_right _ M.ap)
  obtain ⟨hl,hu⟩ := M.node_bounds hn
  have hl' : P.t ≤ Fintype.card C.Node :=
    ht.trans ((Nat.le_mul_of_pos_right _ (P.pos.trans_le ht)).trans hl)
  refine ⟨_,hl',G,hu.trans (P.seventh hs),?_⟩
  intro H hH h
  obtain ⟨p,_,hr,hg⟩ := hh H hH h
  exact ⟨p,mem_univ _,hr,hg⟩

end Pairwise.Param

/-- Quantitative all-pairs lower bound via a chain of primitive lattice steps. -/
theorem theorem5 : Theorem5 := by
  refine ⟨2^28*512^80,1,?_⟩
  intro b hb N
  let c := 512*b
  let s := (c^102).factorial*(N+1)
  have hs : N+1 ≤ s := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  have ht : s ≤ s^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
  let P : Pairwise.Param := ⟨c,by unfold c; omega,by unfold c; omega,s^2,by omega,
    dvd_pow (show (c^102).factorial ∣ s from dvd_mul_right ..) (by decide : 2 ≠ 0)⟩
  obtain ⟨k,hk,G,hg,hh⟩ := P.hard (show 256*b < c by unfold c; omega) (s := s) rfl
  have hn : N ≤ P.t := (show N ≤ s by omega).trans ht
  refine ⟨k,hn.trans hk,G,P.t,?_,hh⟩
  rw [show 2^28*512^80*b^80 = 2^28*P.c^80 by
    change 2^28*512^80*b^80 = 2^28*(512*b)^80
    rw [mul_pow,mul_assoc]]
  exact hg

/-- No sub-seventh additive guarantee works on all graphs at any linear budget. -/
theorem theorem2 : Theorem2 := two_of_five theorem5
end Unlayered
