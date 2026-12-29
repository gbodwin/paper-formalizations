import Universal.Room
import Universal.Packet
import Universal.Gap

namespace PolynomialVFT.Universal
open PolynomialVFT.Interval

/-- Largest integer degree allowed by the collision budget. -/
def degree (q D : ℕ) := D*(probe (2*q)).1/(2*q)

/-- A finite test. It uses no threshold extracted from the asymptotics. -/
def fits (q D : ℕ) : Bool :=
  let p := (probe (2*q)).1
  decide (1 ≤ degree q D ∧ q^D ≤ p^(degree q D)*(p/2))

def cap (q D : ℕ) : ℕ :=
  if q ≤ 2^71 ∨ D ≤ 7 then 568*q
  else if fits q D then (probe (2*q)).1 else 8*Nat.clog 2 q*q

variable {q D N : ℕ}

/-- A small gap anywhere below 2q also suffices for the computed largest prime.
The largest affordable degree preserves all the available volume. -/
theorem fits_of_gap (hq : 2^71 < q) (hd : 4 ≤ D)
    (h : ∃ p : ℕ, p.Prime ∧ p ≤ 2*q ∧ (2*q-p)*(2*Nat.clog 2 (2*q)+2) ≤ p) :
    fits q D = true := by
  let p := (probe (2*q)).1
  obtain ⟨r,hr,hl,hh⟩ := h
  have hrp : r ≤ p := (probe_spec _).2.2.1 r hr hl
  have hp : 2 ≤ p := hr.two_le.trans hrp
  have hu : p < 2*q := (choose_prime hq.le).2.2.1
  have hb : Band p q D := by
    right
    exact (Nat.mul_le_mul (by omega : 2*q-p ≤ 2*q-r)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.clog_mono_right 2 hu.le)) 2)).trans
        (hh.trans hrp)
  obtain ⟨d,hd1,_,_,hv,hc⟩ := select hp (by omega : p ≤ 3*(p/2)) hu hd hb
  have hle : d ≤ degree q D := (Nat.le_div_iff_mul_le (by omega : 0 < 2*q)).mpr
    (by rw [mul_comm]; exact hc)
  apply decide_eq_true
  exact ⟨hd1.trans hle,hv.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega : 0 < p) hle))⟩

theorem bounded (h : Estimate) :
    ∃ C : ℕ, ∀ q D : ℕ, cap q D ≤ C*q := by
  obtain ⟨N,hN⟩ := short_interval h
  refine ⟨568 + 8*Nat.clog 2 N,fun q D => ?_⟩
  unfold cap
  rw [Nat.add_mul]
  split
  · omega
  next hr =>
    split
    · have := (probe_spec (2*q)).1
      omega
    next hfail =>
      have hh : q ≤ N := by
        by_contra! hlt
        exact hfail (fits_of_gap (by omega) (by omega) (hN (2*q) (by omega)))
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 (Nat.clog_mono_right 2 hh))).trans
        (Nat.le_add_left _ _)

/-- The fast branch realizes the bound using exactly p distinct functions. -/
theorem prime_case {V : Type} [Fintype V] (rank : V ≃ Fin (Fintype.card V))
    (hq : 2^71 < q) (hD : D = Nat.clog q (Fintype.card V))
    (hd : 7 < D) (hf : fits q D = true) : Family rank q D 1 (probe (2*q)).1 := by
  let p := (probe (2*q)).1
  let d := degree q D
  have ht : 1 ≤ d ∧ q^D ≤ p^d*(p/2) := of_decide_eq_true hf
  have h1 : 1 < q := by omega
  have he : q < Fintype.card V := by
    have hh := (Nat.lt_clog_iff_pow_lt h1).mp
      (by omega : 1 < Nat.clog q (Fintype.card V))
    simpa using hh
  have hv : Fintype.card V ≤ p^d*(p/2) :=
    (Nat.le_pow_clog h1 _).trans (by rw [← hD]; exact ht.2)
  have hu : p < 2*q := (choose_prime hq.le).2.2.1
  have hp : 2 ≤ p := (choose_prime hq.le).1.two_le
  have hx : 2*q*d ≤ D*p := Nat.mul_div_le _ _
  have hle : d ≤ D := Nat.le_of_mul_le_mul_left
    (hx.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right D hu.le)) (by omega : 0 < 2*q)
  have hl : d ≤ depth V := hle.trans (hD.le.trans (Range52.depth_bound (by omega)))
  obtain ⟨H,hi,hc,hb,hr⟩ := generated rank hq.le he ht.1 (p:=p) rfl hv
  refine ⟨Fin p,_,H,by rw [Fintype.card_fin]; omega,by rw [Fintype.card_fin],
    hi,?_,hb,fun i => Or.inl (Or.inr ⟨p,i.val,d,hu,i.isLt,hl,hr i⟩)⟩
  intro x y hxy
  rw [Fintype.card_fin,one_mul]
  exact (Nat.mul_le_mul_left q (hc x y hxy)).trans (by nlinarith only [hx])

theorem construct {V : Type} [Fintype V] (rank : V ≃ Fin (Fintype.card V))
    (hq : 2 ≤ q) (hn : q ≤ Fintype.card V) (hD : D = Nat.clog q (Fintype.card V)) :
    Family rank q D 1 (cap q D) := by
  unfold cap
  split
  next hr => exact seven rank hq hn hD hr.symm
  next hr =>
    split
    next hf => exact prime_case rank (by omega) hD (by omega) hf
    next => exact packet rank (by omega) hn (by omega)

end PolynomialVFT.Universal
