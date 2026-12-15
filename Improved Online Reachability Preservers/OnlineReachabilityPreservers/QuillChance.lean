import OnlineReachabilityPreservers.QuillColors

/-! A prescribed set of h other labels costs at most a fraction q to the power minus h. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Quill
open Finset Corner
local notation "Before" => SourceAudit.BeforeIn
variable {n p k q B i j t C M : ℕ} {rows : Family n p} {S : Finset (Point n p)}
variable {e : Point n p} {T : Mask n p}

theorem chance (off : Away e T) (q : ℕ) :
    q^width T * (univ.filter fun f : Palette n p q => T ≤ boxOf e f).card ≤
      Fintype.card (Palette n p q) := by
  classical
  let A := univ.filter fun f : Fin p → Fin q => ∀ i ∈ T.1, f i = f e.1
  let C := univ.filter fun g : Fin n → Fin q => ∀ a ∈ T.2, g a = g e.2
  have sub : (univ.filter fun f : Palette n p q => T ≤ boxOf e f) ⊆ A ×ˢ C := by
    intro f m
    have h := (mem_filter.mp m).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun i on => (mem_filter.mp (h.1 on)).2⟩,
      mem_filter.mpr ⟨mem_univ _,fun a on => (mem_filter.mp (h.2 on)).2⟩⟩
  refine (Nat.mul_le_mul_left _ (card_le_card sub)).trans ?_
  rw [width,pow_add,card_product,mul_mul_mul_comm,Fintype.card_prod]
  convert Nat.mul_le_mul (fixing T.1 e.1 off.1 q) (fixing T.2 e.2 off.2 q) using 1
  congr 3 <;> ext <;> simp [A,C]

def cost (q : ℕ) (F : Finset (Mask n p)) (w : Mask n p → ℚ) : ℚ :=
  ∑ T ∈ F, w T / (q : ℚ)^width T

def bill (F : Finset (Mask n p)) (w : Mask n p → ℚ) (R : Mask n p) : ℚ :=
  ∑ T ∈ F, if T ≤ R then w T else 0

theorem one [NeZero q] (off : Away e T) {z : ℚ} (pos : 0 ≤ z) :
    ∑ f : Palette n p q, (if T ≤ boxOf e f then z else 0) ≤
      Fintype.card (Palette n p q) * (z / (q : ℚ)^width T) := by
  have hq : 0 < q := NeZero.pos q
  rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_div_assoc,
    le_div_iff₀ (by positivity)]
  have h : (q:ℚ)^width T * (univ.filter fun f : Palette n p q => T ≤ boxOf e f).card ≤
      (Fintype.card (Palette n p q):ℚ) := by exact_mod_cast chance off q
  linarith only [mul_le_mul_of_nonneg_right h pos]

end OnlineReachabilityPreservers.Comparison.Quill
