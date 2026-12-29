import PartialEFT.Structural

namespace PartialEFT.Structural
open Finset
open scoped ENNReal
variable {V E : Type} [DecidableEq V] {k a b s r : ℕ}

/-- Remove every edge touching a failed vertex. -/
def surviving (G : Graph V E) (D : Finset E) (S : Finset V) :=
  D.filter fun e => G.left e ∉ S ∧ G.right e ∉ S

/-- Definition 1, vertex-fault variant with both endpoints surviving. -/
def VFT (G : Graph V E) (w : E → ℝ≥0∞) (D H : Finset E) (f stretch : ℕ) :=
  H ⊆ D ∧ ∀ S : Finset V, S.card ≤ f → ∀ x y, x ∉ S → y ∉ S →
    G.dist w (surviving G H S) x y ≤ stretch * G.dist w (surviving G D S) x y

/-- The numerical structural estimate attributed to [7], restricted
to integral N/f ≥ 2. It is an explicit premise, used only in this aside. -/
def VertexUpper (k b s : ℕ) :=
  ∀ n f : ℕ, 2 ≤ n → 0 < f → s ≤ n*f →
    ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] (G : Graph X Y),
    Fintype.card X = n*f → ∀ w : Y → ℝ≥0∞, (∀ e, w e ≠ ⊤) →
    ∃ H, VFT G w univ H f (2*k-1) ∧ H.card ≤ b*(f^2*gamma n k)

/-- The hypothetical lower bound need only supply one positive f
per sufficiently large target order n. -/
def VertexHard (k a r : ℕ) :=
  ∀ n : ℕ, r ≤ n → ∃ f : ℕ, 0 < f ∧
    ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (_ : DecidableEq X) (G : Graph X Y),
    Fintype.card X = n*f ∧ ∃ w : Y → ℝ≥0∞, (∀ e, w e ≠ ⊤) ∧
      ∀ H, VFT G w univ H f (2*k-1) → f^(k-1)*(n*f)^(k+1) ≤ a*H.card^k

theorem vertex_implication (hk : 0 < k) (up : VertexUpper k b s)
    (low : VertexHard k a r) : Extremal k := by
  refine ⟨a*b^k,s+r+2,fun n hn => ?_⟩
  obtain ⟨f,pos,X,Y,ix,iy,dx,G,eq,w,fin,h⟩ := low n (by omega)
  obtain ⟨H,eft,hi⟩ := up n f (by omega) pos ((by omega : s ≤ n).trans
    (Nat.le_mul_of_pos_right _ pos)) X Y G eq w fin
  refine ⟨gamma n k,attained n k,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pos (2*k))
  calc
    n^(k+1)*f^(2*k) = n^(k+1)*f^((k-1)+(k+1)) := by
      rw [show (k-1)+(k+1)=2*k by omega]
    _ = f^(k-1)*(n*f)^(k+1) := by rw [pow_add f,mul_pow n]; ring
    _ ≤ a*H.card^k := h H eft
    _ ≤ a*(b*(f^2*gamma n k))^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _)
    _ = _ := by rw [mul_pow,mul_pow _ (gamma n k),← pow_mul]; ring

end PartialEFT.Structural
