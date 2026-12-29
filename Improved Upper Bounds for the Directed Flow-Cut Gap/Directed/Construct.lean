import Directed.Small
namespace Directed.Program
open Finset Witness
variable {K V : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [LinearOrder V] [Fintype V] {L ρ : K} {D m : ℕ}

def construct (G : V → V → Prop) [DecidableRel G] (L ρ : K) (m D : ℕ) (coin : Tape) :=
  let n := Fintype.card V
  let A := (4:K)^m
  if L^3 ≤ (n:K)*(32*A)^3 then smallCut V L coin else
    let p := params n L A
    let F := 96*(A*(1/L))*n*(D+1:K)*ρ / (p.1*p.2*(1/L)^2)
    compute G L F m D coin

theorem construct_spec [FloorSemiring K] (G : V → V → Prop) [DecidableRel G] (coin : Tape)
    (hD : Fintype.card V ≤ 2^D) (hp : 0 < ρ) (hρ : (Fintype.card V:K)^3 < ρ^m)
    (hl : 1 ≤ L) (hlN : L ≤ (Fintype.card V:K)) :
    let Y := construct G L ρ m D coin
    Transversal G L Y ∧ (Y.card:K)^2 ≤ ((Fintype.card V:K)/L)^3 * (factor m D ρ)^2 := by
  let A := (4:K)^m
  let n : K := Fintype.card V
  have ha : 1 ≤ A := one_le_pow₀ (by norm_num)
  have ha' := zero_lt_one.trans_le ha
  have ht : 1 ≤ 32*A := by linarith
  have hz : 0 ≤ loss m D ρ := by unfold loss; positivity
  have hl' := zero_lt_one.trans_le hl
  have hn' : 0 < n := hl'.trans_le hlN
  unfold construct
  dsimp only
  by_cases small : L^3 ≤ n*(32*A)^3
  · rw [ite_eq_left small]
    constructor
    · exact smallCut_spec G hl coin
    · refine le_trans (pow_le_pow_left₀ (by positivity)
        (Nat.cast_le (α := K) |>.mpr (card_le_univ _)) 2) ?_
      rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      change n^2 * L^3 ≤ n^3 * ((1+loss m D ρ)*(32*A)^3)^2
      have e : (32*A)^3 ≤ ((1+loss m D ρ)*(32*A)^3)^2 := by
        apply le_trans _ (le_self_pow₀ (factor_one m D hp) (by decide : 2 ≠ 0))
        exact le_mul_of_one_le_left (by positivity) (by linarith)
      calc
        _ ≤ n^2*(n*(32*A)^3) := by gcongr
        _ = n^3*(32*A)^3 := by ring
        _ ≤ _ := by gcongr
  rw [ite_eq_right small]
  let p := params (Fintype.card V) L A
  let h := p.1
  let r := p.2
  obtain ⟨hh,hhn,hd,hsm,hL,hr,hrh,hb,hb'⟩ := params_spec ha hl hlN (lt_of_not_ge small)
  change 0 < h at hh
  change 0 < r at hr
  let T := A*(1/L)
  let F := 96*T*n*(D+1:K)*ρ / (h*r*(1/L)^2)
  have hf : 0 < F := by unfold F T; positivity
  have cfg : Settings (Fintype.card V) h r D (1/L) T ρ F :=
    ⟨by positivity,hp,hf,hsm,hL,hD,hh,hhn.trans hD,hr,hrh,hb,
      div_mul_cancel₀ _ (by positivity)⟩
  obtain ⟨hy,hc⟩ := compute_spec G coin hl cfg (m := m) le_rfl hρ
  refine ⟨hy,algebra hn'.le hl' (by positivity) (by positivity) (by positivity) hz ht hd hb' ?_⟩
  refine (mul_le_mul_of_nonneg_right hc (by positivity : (0:K) ≤ h*r)).trans_eq ?_
  change _ = loss m D ρ*n*L
  unfold F T A loss
  field_simp
  ring

def cut (G : V → V → Prop) [DecidableRel G] (L : K) (coin : Tape) :=
  let m := depth (Fintype.card V)
  construct G L (2^(4*m)) m (m^2) coin

/-- Uniform over every tape. The proof places no assumptions on independent
bits, their distribution, or how ties are resolved between the two orders. -/
theorem cut_spec [FloorSemiring K] (G : V → V → Prop) [DecidableRel G] (coin : Tape)
    (hl : 1 ≤ L) (hlN : L ≤ (Fintype.card V:K)) :
    let Y := cut G L coin
    Transversal G L Y ∧ (Y.card:K)^2 ≤ ((Fintype.card V:K)/L)^3 *
      ((2:K)^(45*depth (Fintype.card V)))^2 := by
  let m := depth (Fintype.card V)
  have hm : 1 ≤ m := depth_pos _
  have hn := depth_le (Fintype.card V)
  have e : (Fintype.card V:K)^3 < ((2:K)^(4*m))^m := calc
    _ ≤ ((2:K)^(m^2))^3 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn) _
    _ < _ := by
      rw [← pow_mul,← pow_mul]
      apply pow_lt_pow_right₀ (by norm_num)
      nlinarith
  obtain ⟨ha,hc⟩ := construct_spec G coin hn (by positivity) e hl hlN
  have hf := factor_one m (m^2) (show 0 < (2:K)^(4*m) by positivity)
  have h := zero_le_one.trans hf
  have hL := zero_lt_one.trans_le hl
  exact ⟨ha,hc.trans (by gcongr; exact exponential hm)⟩
end Directed.Program
