import GraphRegularity.Core
noncomputable section
open Finset
namespace GraphRegularity

def tw : ℕ → ℕ
  | 0 => 1
  | h+1 => 2 ^ tw h

theorem tw_mono : StrictMono tw := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [tw]
  exact Nat.lt_two_pow_self

theorem tw_double (h : ℕ) : 2 * tw h ≤ tw (h+1) := by
  suffices ∀ n : ℕ, 2*n ≤ 2^n by rw [tw]; exact this _
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hn : n < 2^n := Nat.lt_two_pow_self
    omega

theorem tower_height (k t : ℕ) : tower k t ≤ tw (k + 5*t) := by
  induction t with
  | zero => simp [tower]
  | succ t ih =>
    let h := k + 5*t
    let m := tw h
    let q := tower k t
    have hq : q ≤ m := ih
    have hk : k ≤ m := (Nat.le_add_right _ _).trans (tw_mono.id_le h)
    have hm : 1 ≤ m := tw_mono.monotone (Nat.zero_le h)
    have ht : 9*m + 1 ≤ tw (h+4) := by
      have h1 := tw_double h
      have h2 := tw_double (h+1)
      have h3 := tw_double (h+2)
      have h4 := tw_double (h+3)
      change 2 * tw (h+1) ≤ tw (h+2) at h2
      change 2 * tw (h+2) ≤ tw (h+3) at h3
      change 2 * tw (h+3) ≤ tw (h+4) at h4
      unfold m at *
      omega
    rw [tower,show k + 5*(t+1) = (h+4)+1 by unfold h; omega,tw]
    have hp : (4^q)^4*k ≤ 2^(9*m) := by
      rw [show 4 = (2:ℕ)^2 by rfl,← pow_mul,← pow_mul,show 9*m = 8*m+m by omega,pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
        (hk.trans Nat.lt_two_pow_self.le)
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) ht)
    have hq' : q+1 ≤ 2^(9*m) :=
      (show q+1 ≤ 2^m from Nat.lt_of_le_of_lt hq Nat.lt_two_pow_self).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    rw [pow_succ 2 (9*m),mul_two]
    exact Nat.add_le_add hq' hp

theorem label_height {i k : ℕ} (h : i ≤ tower k k) :
    Fintype.card (Label i) ≤ tw (6*k+2) := by
  rw [label_card,show 4 = (2:ℕ)^2 by rfl,← pow_mul,tw]
  apply Nat.pow_le_pow_right (by decide)
  apply le_trans _ (tw_double (6*k))
  have ht := tower_height k k
  rw [show k + 5*k = 6*k by omega] at ht
  omega

variable {V : Type} [Fintype V]

theorem theorem2 (G : Graph V) (hu : ∀ p, |G.adj p| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ i, Fintype.card (Label i) ≤ 2^⌊1 / ε^2⌋₊ ∧
      ∃ (f : V → Label i) (H : Graph V), H.node = (fun _ => 1) ∧ ConstantOn f H ∧
      ∀ C, |rect (G.adj - H.adj) C| ≤ 4 * ε * (Fintype.card V : ℝ)^2 := by
  obtain ⟨i,hi,f,H,hd,hf,he⟩ :=
    theorem4_weak G (by positivity : 0 < 2*ε) (dense G.adj hu _)
  refine ⟨i,?_,f,H,hd,hf,fun C => (he C).trans (le_of_eq (by ring))⟩
  rw [label_card,show 4 = (2:ℕ)^2 by rfl,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.le_floor
  push_cast
  have hi' := (lt_div_iff₀ (by positivity : 0 < (2*ε)^2)).mp (Nat.lt_ceil.mp hi)
  apply (le_div_iff₀ (by positivity : 0 < ε^2)).mpr
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sq_nonneg ε)]

theorem theorem3 (G : Graph V) (hu : ∀ p, |G.adj p| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ i, Fintype.card (Label i) ≤ tw ⌊1 / ε^2⌋₊ ∧
      ∃ (f : V → Label i) (H : Graph V), H.node = (fun _ => 1) ∧ ConstantOn f H ∧
      ∀ C, Within f C → tests (G.adj - H.adj) C ≤ 16 * ε * (Fintype.card V : ℝ)^2 := by
  by_cases h : 4*ε < 1
  · obtain ⟨i,hi,f,H,hd,hf,he⟩ :=
      theorem4_strong G (by positivity : 0 < 4*ε) (dense G.adj hu _)
    refine ⟨i,(label_height hi).trans (tw_mono.monotone ?_),f,H,hd,hf,
      fun C hC => (he C hC).trans (le_of_eq (by ring))⟩
    apply Nat.le_floor
    push_cast
    have hk : (rounds (4*ε) : ℝ) < 1 / (4*ε)^2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hh := (lt_div_iff₀ (by positivity : 0 < (4*ε)^2)).mp
      (show (rounds (4*ε) : ℝ) - 1 < 1 / (4*ε)^2 by linarith)
    apply (le_div_iff₀ (by positivity : 0 < ε^2)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ 1+4*ε by positivity)]
  · let H : Graph V := ⟨fun _ => 1, fun _ => 0, fun _ => zero_lt_one,fun _ => le_rfl,fun _ => rfl⟩
    refine ⟨0,?_,fun _ _ => (false,false),H,rfl,fun _ _ _ _ => rfl,fun C hC => ?_⟩
    · rw [label_card,pow_zero]
      exact tw_mono.monotone (Nat.zero_le _)
    · apply (tests_le _ hC).trans
      apply le_trans (b := ∑ _ : V × V, (1:ℝ))
      · apply sum_le_sum
        intro p _
        simpa [H,Graph.adj,full] using hu p
      · have he : (∑ _ : V × V, (1:ℝ)) = (Fintype.card V : ℝ)^2 := by
          simp [Fintype.card_prod,sq]
        rw [he]
        exact le_mul_of_one_le_left (sq_nonneg _) (by linarith)

end GraphRegularity
