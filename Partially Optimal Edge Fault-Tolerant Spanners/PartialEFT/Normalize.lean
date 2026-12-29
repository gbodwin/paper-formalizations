import PartialEFT.Joint

namespace PartialEFT.Incidence
open Finset
variable {L R E : Type} [Fintype L] [Fintype R] {C n q t : ℕ}

/-- x is within a factor C of n^(r/11), with integer powers. -/
def Window (C n r x : ℕ) : Prop := n^r ≤ (C*x)^11 ∧ x^11 ≤ C^11*n^r

/-- v1 B.2 at the original (point count) parameter. -/
structure Octagon (I : Incidence L R E) (C : ℕ) : Prop where
  lines : Window C (Fintype.card L) 10 (Fintype.card R)
  pointDegree : ∀ x : L, ∃ S : Finset E, (∀ e, e ∈ S ↔ I.point e = x) ∧
    Window C (Fintype.card L) 1 S.card
  lineDegree : ∀ y : R, ∃ S : Finset E, (∀ e, e ∈ S ↔ I.line e = y) ∧
    Window C (Fintype.card L) 2 S.card
  polygons : ∀ j, 2 ≤ j → j ≤ 7 → ¬I.Polygon j

def B2 (C : ℕ) : Prop :=
  ∀ t : ℕ, ∃ (L R E : Type) (_ : Fintype L) (_ : Fintype R) (_ : Fintype E)
    (I : Incidence L R E), t ≤ Fintype.card L ∧ I.Octagon C

theorem chooseScale (pos : 0 < C) (ht : 0 < t) (big : (C*t)^11 ≤ n) :
    ∃ q : ℕ, t ≤ q ∧ (C*q)^11 ≤ n ∧ n ≤ (2*C*q)^11 := by
  have stop : ∃ j : ℕ, n < (C*(j+1))^11 := by
    have a := Nat.le_mul_of_pos_left (n+1) pos
    have b := Nat.pow_le_pow_right (by omega : 0 < C*(n+1)) (by decide : 1 ≤ 11)
    rw [pow_one] at b
    exact ⟨n,by omega⟩
  let q := Nat.find stop
  have u : n < (C*(q+1))^11 := Nat.find_spec stop
  have b : t ≤ q := by
    by_contra! h
    exact u.not_ge ((Nat.pow_le_pow_left (Nat.mul_le_mul_left C h) _).trans big)
  refine ⟨q,b,?_,u.le.trans (Nat.pow_le_pow_left ?_ _)⟩
  · have a := Nat.find_min stop (show q-1 < Nat.find stop by change q-1 < q; omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ q)] at a
    exact le_of_not_gt a
  · exact (Nat.mul_le_mul_left C (by omega : q+1 ≤ 2*q)).trans (le_of_eq (by ring))

def factor (C : ℕ) := C*(2*C)^11

theorem window_scale {x r : ℕ} (pos : 0 < C) (hr : 1 ≤ r) (small : r ≤ 11)
    (lo : (C*q)^11 ≤ n) (hi : n ≤ (2*C*q)^11) (h : Window C n r x) :
    q^r ≤ x ∧ x ≤ factor C*q^r := by
  constructor
  · have a : (C*q^r)^11 ≤ (C*x)^11 := calc
      _ ≤ (C^r*q^r)^11 := Nat.pow_le_pow_left
        (Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right pos hr)) _
      _ = ((C*q)^11)^r := by rw [← mul_pow,← pow_mul,← pow_mul,mul_comm r]
      _ ≤ n^r := Nat.pow_le_pow_left lo _
      _ ≤ _ := h.1
    by_contra! bad
    exact a.not_gt (Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_left bad pos) (by decide))
  · have a : x^11 ≤ (factor C*q^r)^11 := calc
      _ ≤ C^11*n^r := h.2
      _ ≤ C^11*((2*C*q)^11)^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _)
      _ = (C*((2*C)^r*q^r))^11 := by rw [← mul_pow,← pow_mul, mul_comm 11,pow_mul,mul_pow,← mul_pow]
      _ ≤ _ := by
        unfold factor
        rw [mul_assoc C]
        exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) small))) _
    by_contra! bad
    exact a.not_gt (Nat.pow_lt_pow_left bad (by decide))

theorem normalize {I : Incidence L R E} (h : I.Octagon C) (pos : 0 < C)
    (lo : (C*q)^11 ≤ Fintype.card L) (hi : Fintype.card L ≤ (2*C*q)^11) :
    I.FullData q (factor C) := by
  obtain ⟨rl,ru⟩ := window_scale pos (by decide) (by decide) lo hi h.lines
  have point : q^11 ≤ Fintype.card L :=
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left q pos) _).trans lo
  have point' : Fintype.card L ≤ factor C*q^11 := by
    rw [mul_pow] at hi
    exact hi.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ pos))
  refine ⟨⟨point,point',ru,?_,h.polygons⟩,rl,?_,?_⟩
  · intro x
    obtain ⟨S,mem,b⟩ := h.pointDegree x
    have z := window_scale pos (by decide) (by decide) lo hi b
    rw [pow_one] at z
    exact ⟨S,z.1,fun e m => (mem e).mp m⟩
  · intro x T m
    obtain ⟨S,mem,b⟩ := h.pointDegree x
    have z := window_scale pos (by decide) (by decide) lo hi b
    rw [pow_one] at z
    exact (card_le_card (show T ⊆ S from fun e a => (mem e).mpr (m e a))).trans z.2
  · intro y
    obtain ⟨S,mem,b⟩ := h.lineDegree y
    exact ⟨S,mem,window_scale pos (by decide) (by decide) lo hi b⟩

theorem fromB2 (pos : 0 < C) (h : B2 C) : ReeTits (factor C) := by
  intro t
  obtain ⟨L,R,E,il,ir,ie,I,n,b⟩ := h ((C*(t+1))^11)
  obtain ⟨q,a,lo,hi⟩ := chooseScale pos (by omega) n
  exact ⟨q,by omega,by omega,L,R,E,il,ir,ie,I,(normalize b pos lo hi).toData⟩

end PartialEFT.Incidence
