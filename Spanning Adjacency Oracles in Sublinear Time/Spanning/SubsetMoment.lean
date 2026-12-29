import Spanning.Cap
import Spanning.ScanBucket

namespace Spanning.Scan
open Color Finset Multi
variable {n l j : ℕ} {V : Type} [Fintype V] [DecidableEq V]

/-- Count selected centers in an arbitrary fixed set of vertices. -/
def marked (S : Finset V) (F : Finset ℕ) (w : V → ℕ) :=
  S.filter fun x => w x ∉ F

theorem subset_moment (S : Finset V) (E F : Finset ℕ) :
    (∑ w ∈ words V E, 2^(marked S F w).card) =
      (E.card+(E \ F).card)^S.card * E.card^(Fintype.card V-S.card) := by
  let g := fun (v : V) (x : ℕ) => if v ∈ S then (if x ∉ F then 2 else 1 : ℕ) else 1
  have inside (v : V) (hv : v ∈ S) : (∑ x ∈ E, g v x) = E.card + (E \ F).card := by
    simp only [g,hv,ite_true,one_moment]
  have outside (v : V) (hv : v ∈ Sᶜ) : (∑ x ∈ E, g v x) = E.card := by
    simp [g,mem_compl.mp hv]
  calc
    _ = ∑ w ∈ words V E, ∏ v, g v (w v) := by
      apply sum_congr rfl
      intro w _
      rw [← prod_mul_prod_compl S]
      have e : ∏ v ∈ Sᶜ, g v (w v) = 1 :=
        prod_eq_one fun v hv => ite_eq_right (mem_compl.mp hv)
      rw [e,mul_one]
      have a : ∏ v ∈ S, g v (w v) = ∏ v ∈ S, (if w v ∉ F then 2 else 1 : ℕ) :=
        prod_congr rfl fun v hv => ite_eq_left hv
      rw [a,← prod_filter,prod_const,marked]
    _ = ∏ v, ∑ x ∈ E, g v x := by rw [words,sum_prod_piFinset E g]
    _ = _ := by
      rw [← prod_mul_prod_compl S,prod_congr rfl inside,prod_congr rfl outside,
        prod_const,prod_const,card_compl]

end Spanning.Scan
