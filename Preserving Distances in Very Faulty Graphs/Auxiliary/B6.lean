import Auxiliary.Terminals
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 62000

namespace VeryFaulty.Unit.Appendix
namespace Additive
open Matching Tracks
theorem shape {V R : Type} [Fintype V] [Fintype R] {E : Edges V} {x y : R → V}
    {l g k m D : ℕ} (rich : Rich E x y l g k) (r : R) (hg : 0 < g) (hm : 0 < m)
    (size : (D*m^2+1)*Fintype.card R < m^D) :
    ∃ A : Core, A.n ≤ Bundle.space (Fintype.card V) (Fintype.card R) (m^D) ((2*m)^D) g ∧
      A.d = (2*m)^D ∧ A.Hard g (m^D*k) ∧ Nonempty A.I := by
  classical
  obtain ⟨M⟩ := Matching.build R size
  let A : Core := ⟨Bundle.N (Box D (2*m)) (Box D m) V R g, Box D (2*m),
    Bundle.left,Bundle.right,
    fun _ _ e => Sum.inl.inj (Sum.inl.inj (Sum.inl.inj e)),
    fun _ _ e => Sum.inr.inj (Sum.inl.inj (Sum.inl.inj e)),
    (by intro _ _ e; cases e),Bundle.graph M E x y g,g+1+l+(g+1)⟩
  have card : Fintype.card (Box D m) = m^D := by simp [Box]
  have hd : A.d = (2*m)^D := by simp [Core.d,A,Box]
  refine ⟨A,?_,hd,?_,Fintype.card_pos_iff.mp (by change 0 < A.d; rw [hd]; exact Nat.pow_pos (by omega))⟩
  · simp only [Core.n,A,Bundle.N,Corridor.Node,Bundle.Place,Bundle.Link,Fintype.card_sum,
      Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Box,Fintype.card_fun,Bundle.space]
    omega
  · rw [← card]; exact Bundle.inner M E x y rich r hg

def Sized (d n : ℕ) := d^30734 ≤ n^15366 ∧ n^15366 < (d+1)^30734

theorem half {n d : ℕ} (hd : Sized d n) (hn : 0 < n) : d^2 ≤ n := by
  apply (Nat.pow_le_pow_iff_left (by decide : 15367 ≠ 0)).mp
  rw [← pow_mul]
  exact hd.1.trans (Nat.pow_le_pow_right hn (by decide))

theorem terminal_budget {n d t : ℕ} (hd : Sized d n) (lo : t^30734 ≤ n)
    (ht : 0 < t) : (t^2+3)*d^2 ≤ 4*n := by
  have q : (t*d)^30734 ≤ n^15367 := by
    rw [mul_pow]; exact (Nat.mul_le_mul lo hd.1).trans (by rw [← pow_succ'])
  have small : (t*d)^2 ≤ n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 15367 ≠ 0)).mp
    rwa [← pow_mul]
  calc
    _ ≤ 4*t^2*d^2 := Nat.mul_le_mul_right _ (by nlinarith)
    _ = 4*(t*d)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ small

theorem raw {t : ℕ} (big : 2^15364+3000000 ≤ t) :
    ∃ A : Core, A.n ≤ t^30733 ∧ A.d = (2*t)^15364 ∧ A.Hard (t^2) (t^30738) ∧ Nonempty A.I := by
  have hp : 0 < t := by omega
  have hh : 100000 ≤ t^16 := (by omega : 100000 ≤ t).trans (Nat.le_pow (by decide))
  let c₀ : C₀ (t^16) := ⟨0,Nat.pow_pos (Nat.pow_pos hp)⟩
  have rich := Tracks.rich (Parabola.tracks 12 ((t^16)^16) (t^16)) c₀
    (Nat.pow_pos hp) (by ring_nf; exact le_rfl : t^14*t^2 ≤ t^16)
  have count := bits (t^16)
  have large : 0 < Fintype.card (R₀ (t^16)) := by
    rw [count]; exact Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos hp))
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp large
  have sel : (15364*t^2+1)*Fintype.card (R₀ (t^16)) < t^15364 := by
    rw [count]; exact Bundle.sphere big
  obtain ⟨A,sz,eq,hard,⟨i⟩⟩ := shape rich r (Nat.pow_pos hp) hp sel
  have fit := sz.trans (Bundle.fits big (Tracks.core hh) count)
  refine ⟨A,fit,eq,⟨hard.1,hard.2.1,fun H sub sm => hard.2.2 H sub (sm.trans_le ?_)⟩,⟨i⟩⟩
  change t^30738 ≤ t^15364*(Fintype.card (R₀ (t^16))*t^14)
  rw [count,show t^15364*(144*(t^16)^960*t^14) = 144*t^30738 by ring]
  exact Nat.le_mul_of_pos_left _ (by decide)

theorem build {u n : ℕ} (hu : 2^15364+3000000 ≤ u) (hn : u^30734 ≤ n) :
    ∃ (A : Core) (g k β : ℕ), A.n = n ∧ Sized A.d n ∧ A.Hard g k ∧
      n < g^30734 ∧ n^20001 ≤ k^20000 ∧
      β < g ∧ n ≤ β^30735 ∧ (g+3)*A.d^2 ≤ 4*n ∧ 0 < A.d := by
  obtain ⟨t,ht,lo,hi⟩ := OracleFamily.choose_scale (by decide) (by omega) hn
  have big := hu.trans ht
  have hp : 0 < t := by omega
  obtain ⟨A,fit,eq,hard,⟨i⟩⟩ := raw big
  have small : 2*A.n ≤ n := by
    apply (Nat.mul_le_mul (show 2 ≤ t by omega) fit).trans
    rw [← pow_succ']; exact lo
  obtain ⟨d,d₁,d₂⟩ := root (n^15366) 30734 (by decide)
  have spec : Sized d n := ⟨d₁,d₂⟩
  have side : A.d ≤ d := by
    have a : (2*t)^15364 ≤ t^15365 := by
      rw [mul_pow]; exact (Nat.mul_le_mul_right (t^15364) (by omega : 2^15364 ≤ t)).trans
        (by rw [← pow_succ'])
    rw [eq]; apply a.trans
    by_contra! bad
    have p := (Nat.pow_le_pow_left bad 30734).trans
      (powers hp (by decide : 15365*30734 ≤ 30734*15366))
    exact d₂.not_ge (p.trans (Nat.pow_le_pow_left lo 15366))
  have n16 : 16 ≤ n := (by omega : 16 ≤ t).trans ((Nat.le_pow (by decide)).trans lo)
  have space := room (half spec (by omega)) n16
  obtain ⟨B,v,w,l,_⟩ := A.resize hard i side (by omega : A.n+2*d ≤ n)
  refine ⟨B,t^2,_,t,v,by rw [w]; exact spec,l,?_,?_,by simpa using (Nat.pow_lt_pow_right (by omega : 1 < t) (by decide : 1 < 2)),hi,
    by rw [w]; exact terminal_budget spec lo hp,?_⟩
  · apply lt_of_le_of_lt hi
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by omega) (by decide)
  · exact (Nat.pow_le_pow_left hi _).trans (powers hp (by decide))
  · rw [w]; apply lt_of_lt_of_le _ side; rw [eq]; exact Nat.pow_pos (by omega)

end Additive
end VeryFaulty.Unit.Appendix
