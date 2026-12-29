import Spanning.Flex
import Spanning.ShuffleBatch

namespace Spanning.Prepare
open Color Finset
variable {n D C r : ℕ} {G : Graph (Vertex n)}

noncomputable def misses (G : Graph (Vertex n)) (m : Mode) (D C r : ℕ) (w : Vertex n → ℕ) :=
  match m with
  | .three => failures G (centers G D C w) D r (samples n C r)
  | .five => rowFailures G (between G (centers G D C w)) D r (samples n C r)

def passes (G : Graph (Vertex n)) (m : Mode) (D C r : ℕ) (z : Choices n) :=
  z.1 ∉ badCenters G D C ∧ z.2 ∉ misses G m D C r z.1

open Classical in
theorem pass_rate (m : Mode) (hn : 1 < n)
    (dp : 0 < D) (cp : 0 < C) (rp : 0 < r)
    (lower : ∀ v, D ≤ C*deg G v) (upper : ∀ v, deg G v ≤ C*D) :
    let E := runs G D C r
    n^22 * (E.filter fun z => ¬passes G m D C r z).card ≤ E.card := by
  intro E
  have lo : ∀ v, D ≤ C*(hood G v).card :=
    fun v => (lower v).trans (Nat.mul_le_mul_left _ (deg_le _ _))
  have hx := centers_ok G (by simpa using hn) dp cp lo
  rw [Fintype.card_fin] at hx
  have hy : ∀ w ∈ words (Vertex n) (range D), 2^(25*Nat.clog 2 n)*(misses G m D C r w).card ≤
      n^2 * (pool G (samples n C r)).card := by
    intro w _
    cases m with
    | three => exact missed_bound _ dp cp rp upper
    | five => exact five_missed hn _ dp cp rp upper
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n+1+n^2 by omega)
  rw [← Nat.mul_assoc,Nat.mul_comm (n+1+n^2)]
  apply le_trans (Nat.mul_le_mul_right _ (failure_factor hn))
  apply le_trans _ (trials_bound hx hy)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro z hz
  obtain ⟨live,no⟩ := mem_filter.mp hz
  exact Classical.byContradiction fun h => no (trials_safe live h)

def quality (G : Graph (Vertex n)) (m : Mode) (D C r : ℕ) (H : Graph (Vertex n)) :=
  match m with
  | .three => Spanner G H 3 ∧ r*H.card ≤ (C*C+426*C*(C+1))*Nat.clog 2 n*n^2
  | .five => Spanner G H 5 ∧ D*r*H.card ≤ D*r*n+(C+1)*(426*C*Nat.clog 2 n)^2*n^2

theorem any_good (s : Simple G) (hn : 1 < n) (scale : D ≤ C*n) (b : r ≤ C*D)
    {z : Choices n} (hz : z ∈ runs G D C r) {m : Mode} (pass : passes G m D C r z)
    {es : List (Edge n)} (sub : stream z.2 ⊆ es) (ok : ∀ e ∈ es, Link G e.1 e.2) :
    quality G m D C r (response G m (centers G D C z.1) es) := by
  classical
  obtain ⟨hc,he⟩ := mem_product.mp hz
  have a := center_supply hc pass.1
  simp only [Fintype.card_fin] at a
  have all : Covered G (centers G D C z.1) := spoke G (range (D-100*C*Nat.clog 2 n)) z.1
  have l := Nat.clog_pos (by decide : 1 < 2) hn
  cases m with
  | three =>
    have hit : HeavyHit G (centers G D C z.1) D r z.2 :=
      Classical.byContradiction fun no => pass.2 (mem_filter.mpr ⟨he,no⟩)
    have q := three_any s sub ok all a.1 hit
    exact ⟨q.1,q.2.trans (combined_size scale l b a.2)⟩
  | five =>
    have hit : RowHit (between G (centers G D C z.1)) D r z.2 :=
      Classical.byContradiction fun no => pass.2 (mem_filter.mpr ⟨he,no⟩)
    have q := five_any s sub ok all a.1 hit
    refine ⟨q.1,?_⟩
    rw [Nat.mul_assoc D r]
    exact (Nat.mul_le_mul_left D q.2).trans (five_arith scale l b a.2)

end Spanning.Prepare
