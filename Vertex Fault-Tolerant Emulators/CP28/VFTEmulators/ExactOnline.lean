import VFTEmulators.RealTail
import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace VFTEmulators.Live.Input
open Finset
open scoped Classical ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {d : ℕ}
  (X : Input V) (f : ℕ) (c : Coins V d) {a e : Sym2 V} {p : V × V}

local notation "N" => Fintype.card V
def scale (n f : ℕ) : ℝ := ((n:ℝ)*f) ^ ((1:ℝ)/3)

theorem cube (n f : ℕ) : scale n f ^ 3 = (n:ℝ)*f := by
  unfold scale
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem atLeast {n : ℕ} (hf : 0 < f) (hn : 0 < n) : 1 ≤ scale n f := by
  have h : 0 ≤ scale n f := Real.rpow_nonneg (by positivity) _
  apply (pow_le_pow_iff_left₀ zero_le_one h (by decide : 3 ≠ 0)).mp
  rw [one_pow,cube]
  exact_mod_cast (Nat.mul_pos hn hf : 1 ≤ n*f)

/-- Symbols 0 and 1 carry the success and failure probabilities. Only the
zero test is used in pairs, and the other two symbols have mass zero. -/
def paperCoin {n : ℕ} (hf : 0 < f) (hn : 0 < n) : Law.Coin 4 :=
  Law.coin (1 / scale n f ^ 2) (by positivity)
    (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (atLeast f hf hn) (n := 2))
      |>.trans (by norm_num))

def paperRun (w : Coins V 2) := algorithm1 X.G X.W f 2 (toss w)

def sizeLimit (n f : ℕ) : ℝ :=
  1032*(n:ℝ)*f + 16544*n*scale n f*overhead n

/-- Lemma 2.7 with exact real sampling bias. The ceiling is used only to
estimate the tail, never in the distribution of the online run. -/
theorem lemma_2_7 (hf : 0 < f) (hn : 0 < N) :
    let law := paperCoin f hf hn
    law.p 0 = 1 / scale N f ^ 2 ∧
    Law.prob law (univ : Finset (Coins V 2)) = 1 ∧
    (∀ w, Emulator X.G (X.paperRun f w) (undirected X.W) f 5) ∧
    ∃ B : Finset (Coins V 2), ((N:ℝ)+1)^7 * Law.prob law B ≤ 1 ∧
      ∀ w ∉ B, ((X.paperRun f w).card : ℝ) ≤ sizeLimit N f := by
  intro law
  refine ⟨rfl,Law.total _,fun w => lemma_2_2 X.G X.W f 2 (toss w),?_⟩
  let s := scale N f
  let b := ⌈s⌉₊
  have h1 : 1 ≤ s := atLeast f hf hn
  have sp : 0 < s := zero_lt_one.trans_le h1
  have sb : s ≤ (b:ℝ) := Nat.le_ceil _
  have bp : (0:ℝ) < b := sp.trans_le sb
  have bpos : 0 < b := by exact_mod_cast bp
  have bs : (b:ℝ) ≤ 2*s := by
    have l : (b:ℝ) < s+1 := Nat.ceil_lt_add_one sp.le
    linarith
  have scale0 : N*f ≤ b^3 := by
    have h := pow_le_pow_left₀ sp.le sb 3
    unfold s at h
    rw [cube] at h
    exact_mod_cast h
  have p : law.p 0 = 1/s^2 := rfl
  have lower : 1/((b^2:ℕ):ℝ) ≤ law.p 0 := by
    rw [p,Nat.cast_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ sp.le sb _)
  have upper : law.p 0 ≤ 4/((b^2:ℕ):ℝ) := by
    rw [p,Nat.cast_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [pow_le_pow_left₀ bp.le bs 2]
  obtain ⟨B,h,ok⟩ := X.weighted f law hf hn bpos scale0 lower upper
  refine ⟨B,h,fun w hw => ?_⟩
  have out : ((X.paperRun f w).card : ℝ) ≤ exactCap N f b := by
    unfold paperRun
    exact_mod_cast ok w hw
  apply out.trans
  unfold exactCap sizeLimit
  push_cast
  calc
    _ ≤ 1032*(N:ℝ)*f + 8272*N*(2*s)*overhead N := by gcongr
    _ = _ := by unfold s; ring

theorem logarithmic (n : ℕ) : L n ≤ 8*Nat.clog 2 (n+1)+1 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_succ 2,mul_comm 8,pow_mul]
  have h := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) (n+1)) 8
  have pos : 0 < (n+1)^8 := by positivity
  omega

end
end VFTEmulators.Live.Input
