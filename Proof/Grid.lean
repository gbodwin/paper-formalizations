import Sampler13
namespace LightEFTSpanners.NativeWeighted.Layers.Exact
open Finset Raw Raw.Binary CorrectedRuntime
open scoped NNReal
variable {n m N q b f : ℕ} {p : Ports n m N} {G : Graph (Fin n) (Fin m)}
variable {w : Fin m → ℝ≥0} {A H B : Ids m} {d : Rows n m} {T : Fin (q+1) → Ids m}

def grid (d : Rows n m) (A : Ids m) := ∏ e ∈ A, (d.cost e).den

theorem grid_pos (d : Rows n m) (A : Ids m) : 0 < grid d A :=
  prod_pos fun _ _ => Rat.den_pos _

theorem grid_bound (hd : Represents d G w A b) : grid d A ≤ 2^(b*m) := by
  have hm : A.card ≤ m := by simpa using card_le_univ A
  unfold grid
  refine le_trans (prod_le_prod (fun e he => (hd.bits e he).2.le)) ?_
  rw [prod_const,pow_mul]
  exact Nat.pow_le_pow_right (by positivity) hm

theorem integral (hd : Represents d G w A b) (hs : B ⊆ A) :
    ∃ z : ℤ, (totalWeight w B:ℝ)*grid d A = z := by
  unfold totalWeight
  rw [NNReal.coe_sum]
  induction B using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert e B he ih =>
    obtain ⟨z,hz⟩ := ih ((subset_insert _ _).trans hs)
    have ha := hs (mem_insert_self e B)
    obtain ⟨k,hk⟩ : (d.cost e).den ∣ grid d A :=
      dvd_prod_of_mem (fun i => (d.cost i).den) ha
    refine ⟨(d.cost e).num*(k:ℤ)+z,?_⟩
    rw [sum_insert he,add_mul,hz,← hd.weight e ha,hk,Rat.cast_def]
    push_cast
    rw [← mul_assoc,div_mul_cancel₀ _ (by exact_mod_cast (Rat.den_pos _).ne')]

def exponent (N b m : ℕ) := b*m+N*N+2
def tiny (N b m : ℕ) : ℚ := ((2^exponent N b m:ℕ):ℚ)⁻¹

theorem gap (N : ℕ) (hd : Represents d G w A b) :
    2*((N*N:ℕ):ℝ)*tiny N b m*grid d A < 1 := by
  have h : 2*(N*N)*grid d A < 2^exponent N b m := by
    rw [exponent,pow_add,pow_add]
    have h₁ := Nat.lt_two_pow_self (n:=N*N)
    have h₂ := Nat.mul_le_mul (Nat.le_of_lt h₁) (grid_bound hd)
    nlinarith [show 0 < 2^(b*m)*2^(N*N) by positivity]
  unfold tiny
  rw [Rat.cast_inv,Rat.cast_natCast,mul_right_comm,← div_eq_mul_inv,div_lt_iff₀ (by positivity),one_mul]
  exact_mod_cast h

theorem sharpen (N : ℕ) (hd : Represents d G w A b) (hs : H ⊆ A) (hb : B ⊆ A)
    (h : (totalWeight w H:ℝ) ≤ 2*((totalWeight w B:ℝ)+((N*N:ℕ):ℝ)*tiny N b m)) :
    (totalWeight w H:ℝ) ≤ 2*(totalWeight w B:ℝ) := by
  obtain ⟨x,hx⟩ := integral hd hs
  obtain ⟨y,hy⟩ := integral hd hb
  have hp : (0:ℝ) < grid d A := by exact_mod_cast grid_pos d A
  have ht : (x:ℝ) < 2*(y:ℝ)+1 := by
    rw [← hx,← hy]
    linarith only [gap N hd,mul_le_mul_of_nonneg_right h hp.le]
  have hk : x < 2*y+1 := by exact_mod_cast ht
  apply le_of_mul_le_mul_right _ hp
  rw [hx,mul_assoc,hy]
  exact_mod_cast (show x ≤ 2*y by omega)

end LightEFTSpanners.NativeWeighted.Layers.Exact
