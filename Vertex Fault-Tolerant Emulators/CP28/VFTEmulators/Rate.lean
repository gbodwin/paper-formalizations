import VFTEmulators.General
namespace VFTEmulators
open Finset
open scoped ENNReal
noncomputable section

variable {n f k d : ℕ}

def rateFactor (n k : ℕ) :=
  8*k + (8*k*(2*(k*(16*k)^(k-1)))+2)*(6*Nat.clog 2 (n+1))

theorem cap_factor (hf : 0 < f) (hk : 0 < k) (hn : 0 < n) :
    generalCap n f k ≤ rateFactor n k * n * generalScale n f k := by
  let s := generalScale n f k
  have lower : 4*f ≤ s := (generalScale_exact n f hk).1.1
  have tail : 1+f ≤ 2*n*s := by
    have a := Nat.le_mul_of_pos_left s hn
    rw [mul_assoc]
    omega
  unfold generalCap addedCap rateFactor
  dsimp only
  calc
    _ ≤ 8*k*s*n + (8*k*s*n*(2*(k*(16*k)^(k-1))) + 2*n*s)*(6*Nat.clog 2 (n+1)) := by
      rw [add_assoc (_ * (2*(k*(16*k)^(k-1)))) 1 f]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_left tail _)) _
    _ = _ := by unfold s; ring

theorem scale_cases (hf : 0 < f) (hk : 0 < k) (n : ℕ) :
    generalScale n f k = 4*f ∨
    generalScale n f k ^ k ≤ 2^k * n * (16*k*k)^(k/2) * f^(k/2) := by
  let s := generalScale n f k
  obtain ⟨⟨ge,_⟩,least⟩ := generalScale_exact n f hk
  by_cases eq : s = 4*f
  · exact .inl eq
  right
  have hi : 4*f < s := lt_of_le_of_ne ge (Ne.symm eq)
  have bound : (s-1)^k ≤ n*quotaScale k f^(k/2) :=
    le_of_not_gt (fun lt => least (s-1) (by change s-1 < s; omega) ⟨by omega,lt⟩)
  calc
    _ ≤ (2*(s-1))^k := Nat.pow_le_pow_left (by change s ≤ 2*(s-1); omega) _
    _ = 2^k * (s-1)^k := mul_pow ..
    _ ≤ 2^k * (n*quotaScale k f^(k/2)) := Nat.mul_le_mul_left _ bound
    _ = _ := by rw [quotaScale,mul_pow]; ring

def coefficient (n k : ℕ) := rateFactor n k * (2*(16*k*k))

def Rate (n f k m : ℕ) :=
  m ≤ coefficient n k*n*f ∨
  m^k ≤ coefficient n k^k * n^(k+1) * f^(k/2)

theorem rate_of_cap {m : ℕ} (hf : 0 < f) (hk : 0 < k) (hn : 0 < n)
    (size : m ≤ generalCap n f k) : Rate n f k m := by
  have cap := size.trans (cap_factor hf hk hn)
  have big : 0 < 16*k*k := by positivity
  rcases scale_cases hf hk n with eq|le
  · left
    rw [eq] at cap
    refine cap.trans ?_
    calc
      _ = rateFactor n k * 4 * n * f := by ring
      _ ≤ _ := by
        unfold coefficient
        have : 4 ≤ 2*(16*k*k) := by nlinarith
        gcongr
  right
  have base : (16*k*k)^(k/2) ≤ (16*k*k)^k :=
    Nat.pow_le_pow_right big (Nat.div_le_self ..)
  calc
    _ ≤ (rateFactor n k * n * generalScale n f k)^k := Nat.pow_le_pow_left cap _
    _ = (rateFactor n k * n)^k * generalScale n f k^k := mul_pow ..
    _ ≤ (rateFactor n k * n)^k * (2^k * n * (16*k*k)^(k/2) * f^(k/2)) :=
      Nat.mul_le_mul_left _ le
    _ ≤ (rateFactor n k * n)^k * (2^k * n * (16*k*k)^k * f^(k/2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ base))
    _ = _ := by unfold coefficient; simp only [mul_pow,pow_succ]; ring

variable {V : Type*} [DecidableEq V] [Fintype V]
local notation "N" => Fintype.card V

theorem theorem_1_1_rate (G : Graph V) (W : Sym2 V → ℝ≥0∞)
    (hf : 0 < f) (hk : 0 < k) (hn : 0 < N) :
    ∃ H : Graph V, Emulator G H (undirected W) f (2*k-1) ∧
      (H.card ≤ coefficient N k*N*f ∨
       H.card^k ≤ coefficient N k^k * N^(k+1) * f^(k/2)) := by
  obtain ⟨H,stretch,size⟩ := theorem_1_1 G W hf hk hn
  exact ⟨H,stretch,rate_of_cap hf hk hn size⟩

end
end VFTEmulators
