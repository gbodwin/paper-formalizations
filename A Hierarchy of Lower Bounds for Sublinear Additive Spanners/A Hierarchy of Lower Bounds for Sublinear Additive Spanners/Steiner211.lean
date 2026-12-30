import Decode211
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)

namespace Steiner
open Fintype
variable {n m : ℕ} {W U : Type}

def width (n m : ℕ) := (n+m*2)^2*(scale m*n+1)
def budget (n m : ℕ) := m*((width n m).log2+1)
theorem fit : card (Code n m)≤card (Bits (budget n m)) := by
  simp only [Code,Ids,Dart,Bits,card_prod,card_sum,card_fun,card_fin,card_bool]
  rw [show m*2=2*m by omega, pow_mul,← mul_pow,budget,mul_comm m (_+1),pow_mul]
  apply Nat.pow_le_pow_left
  simpa only [width,Nat.mul_comm 2 m] using (Nat.lt_log2_self (n:=width n m)).le

theorem encode (hn : 0<n) {f : ℕ → ℝ}
    (h : ∀ G : Graph (Fin n), ∃ H : Net n m, Approximates G H f) :
    Nonempty (Oracle (Fin n) (fun d => f d+1) (budget n m)) := by
  choose H a using h
  obtain ⟨e⟩ : Nonempty (Code n m ↪ Bits (budget n m)) :=
    Function.Embedding.nonempty_of_card_le fit
  let : Nonempty (Code n m) := ⟨(fun _ => Sum.inl ⟨0,hn⟩,fun _ => ⟨0,Nat.succ_pos _⟩)⟩
  let read := Function.invFun e
  have j (C : Code n m) : read (e C)=C := Function.leftInverse_invFun e.injective C
  refine ⟨⟨fun G => e (code (H G) hn),fun b => ask (read b),?_,?_⟩⟩
  · intro G x y r h
    rw [j] at h
    exact low (a G) hn x y h
  intro G x y d p
  rw [j]
  exact high (a G) hn x y d p

theorem threshold (hn : 0<n) {f : ℕ → ℝ} {b : ℝ}
    (hard : Hard n (fun d => f d+1) b)
    (h : ∀ G : Graph (Fin n), ∃ H : Net n m, Approximates G H f) :
    b ≤ (budget n m:ℝ) := by
  obtain ⟨E⟩ := encode hn h
  exact hard.2 _ E

end Steiner
end Tower
end
