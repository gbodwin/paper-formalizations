import ScaleStep

namespace GreedyShortcuts.ChainDistance.Context
open Finset DirectedPaths

def reserve (i : ℕ) := 2^27*(2*i^4+16*i^3+72*i^2+208*i+300)

theorem population_arithmetic (i : ℕ) :
    let F := 2^(15+3*i)
    let J := 17+3*i
    let q := 4096*(i+1)^2
    2^J = 4*F ∧ (q^2+1)*(4*F)^(4*J+1) < 2^q := by
  let F := 2^(15+3*i)
  let J := 17+3*i
  let q := 4096*(i+1)^2
  have hJ : 2^J = 4*F := by
    dsimp [J,F]
    rw [show 17+3*i = 2+(15+3*i) by omega,pow_add]
    rfl
  refine ⟨hJ,?_⟩
  change (q^2+1)*(4*F)^(4*J+1) < 2^q
  have hi : i+1 ≤ 2^i := Nat.lt_two_pow_self
  have hq : q^2+1 ≤ 2^(25+4*i) := by
    have hqq : q ≤ 4096*(2^i)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _)
    have hpow : 2^(25+4*i) = 2*(4096*(2^i)^2)^2 := by
      rw [pow_add,mul_comm 4 i,pow_mul]; ring
    rw [hpow]
    have hp : 0 < (4096*(2^i)^2)^2 := by positivity
    have hh := Nat.pow_le_pow_left hqq 2
    omega
  rw [← hJ,← pow_mul]
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ hq)
  rw [← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  dsimp [J,q]
  ring_nf
  omega

theorem reserve_decrease (i δ : ℕ) :
    2*(32*δ)+4*(32*δ)*(4096*(i+1)^2)^2 + (4*(17+3*i)+1)*δ +
      reserve (i+1)*(16*δ) ≤ reserve i*(32*δ) := by
  unfold reserve
  ring_nf
  omega

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)
variable {H : Finset (V × V)} {g : ℕ}

theorem density_down (hH : H ⊆ candidates T.G) (hc : T.RawCap H g)
    (s : V) (n i m : ℕ) (hm : 0 < m)
    (hg : g < (2^i * (16*2^n))^3)
    (hd : T.Dense H s g m (16*2^n)) :
    ∃ r, 0 < r ∧ r ≤ m + reserve i * (16*2^n) ∧ T.Dense H s g r 16 := by
  induction n generalizing i m with
  | zero => exact ⟨m,hm,Nat.le_add_right ..,by simpa using hd⟩
  | succ n ih =>
    let δ := 2^n
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hk : 16*2^(n+1) = 32*δ := by dsimp [δ]; ring
    rw [hk] at hg hd ⊢
    have hF : g < 2^(15+3*i)*δ^3 := by
      apply hg.trans_eq
      rw [pow_add,mul_comm 3 i,pow_mul]
      ring
    have hNext : g < (2^(i+1)*(16*2^n))^3 := hg.trans_eq (by dsimp [δ]; ring)
    obtain ⟨he,hnum⟩ := population_arithmetic i
    have hd' := T.dense_step hH hc hδ (Nat.pow_pos (by decide)) hF hm hd _ _ he hnum
    obtain ⟨r,hr,hbound,hDense⟩ := ih (i+1) _ (by omega) hNext hd'
    have hres := reserve_decrease i δ
    change r ≤ m+2*(32*δ)+4*(32*δ)*(4096*(i+1)^2)^2+(4*(17+3*i)+1)*δ +
        reserve (i+1)*(16*δ) at hbound
    exact ⟨r,hr,by omega,hDense⟩

theorem price_bound_dyadic (hH : H ⊆ candidates T.G) (hc : T.RawCap H g)
    {s t : V} (ht : (s,t) ∈ T.important) (n q : ℕ)
    (hg : g < (16*2^n)^3) (hq : Fintype.card V < 2^q) :
    T.distance H s t < 2^36*(16*2^n)+32+64*q^2 := by
  let K := 16*2^n
  have hK : 0 < K := by dsimp [K]; positivity
  have hd : T.Dense H s g K K := by
    intro u hu hr
    have hseed := T.incoming_seed hH hu hr
    apply lt_of_lt_of_le hg
    change K^3 ≤ _
    rw [show K^3 = K*(K*K) by ring]
    exact Nat.mul_le_mul_right _ hseed
  obtain ⟨r,hr,hle,hD⟩ := T.density_down hH hc s n 0 K hK (by simpa using hg) hd
  have hlt := T.terminal_descent hH hc ht (by decide) hr hD q hq
  have hres : r ≤ 2^36*K := hle.trans (by
    change K + reserve 0*K ≤ _
    rw [← one_add_mul]; exact Nat.mul_le_mul_right _ (by decide))
  change T.distance H s t < 2^36*K+32+64*q^2
  omega
end GreedyShortcuts.ChainDistance.Context
