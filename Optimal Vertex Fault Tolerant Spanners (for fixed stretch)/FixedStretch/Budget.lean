import FixedStretch.Dense
namespace FixedStretch.Rectangle
open Finset Grouping

def scale (r : ℕ) := r*(ratio r)^2
def tax (n f : ℕ) := 2*n*(1+width n)+2*f*width n+2*n+2
def budget (n f r d u w : ℕ) := (scale r-d)*(u*w)/scale r + 3^d * tax n f

theorem scale_pos {r : ℕ} (hr : 0 < r) : 0 < scale r := by
  unfold scale ratio
  positivity

theorem room (d n f : ℕ) : tax n f ≤ 3^d*tax n f :=
  Nat.le_mul_of_pos_left _ (by positivity)

theorem dense_bound {n f r d u w : ℕ} (hr : 0 < r) (hu : u ≤ n) (hw : w ≤ n)
    (hd : 2*(ratio r)^2 ≤ scale r-d) :
    denseBits n r u w + 1 ≤ budget n f r d u w := by
  have h : w/r*u + u/r*w ≤ (scale r-d)*(u*w)/scale r := by
    apply (Nat.le_div_iff_mul_le (scale_pos hr)).mpr
    calc
      _ = (w/r*r*u+u/r*r*w)*(ratio r)^2 := by unfold scale; ring
      _ ≤ (w*u+u*w)*(ratio r)^2 := by
        gcongr <;> apply Nat.div_mul_le_self
      _ = 2*(ratio r)^2*(u*w) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hd
  have h' := room d n f
  unfold tax at h'
  unfold budget tax denseBits oneSide
  have e : (w/r+1+width n)*u + (u/r+1+width n)*w =
      (w/r*u+u/r*w)+(u+w)*(1+width n) := by ring
  rw [e]
  have := Nat.mul_le_mul_right (1+width n) (show u+w ≤ 2*n by omega)
  omega

theorem split_bound {X : Type} [DecidableEq X] {U W A B : Finset X} {n f r d : ℕ}
    (hr : 0 < r) (hd : 2*(ratio r)^2 ≤ scale r-(d+1)) (h : Large U W A B r) :
    budget n f r d (U \ A).card W.card + budget n f r d A.card (W \ B).card +
      2*f*width n + 2*n + 1 ≤ budget n f r (d+1) U.card W.card := by
  obtain ⟨ha,hb,hu,hw⟩ := h
  have hsum : (U \ A).card*W.card+A.card*(W \ B).card+A.card*B.card = U.card*W.card := by
    rw [add_assoc,← Nat.left_distrib,card_sdiff_add_card_eq_card hb,← Nat.right_distrib,
      card_sdiff_add_card_eq_card ha]
  have hcut : U.card*W.card ≤ (ratio r)^2*(A.card*B.card) := by
    exact (Nat.mul_le_mul hu.le hw.le).trans_eq (by ring)
  have hp : 0 < (ratio r)^2 := by unfold ratio; positivity
  have hcut' := hcut.trans (Nat.mul_le_mul_right _ (show (ratio r)^2 ≤ scale r-d by omega))
  let a := (U \ A).card*W.card
  let b := A.card*(W \ B).card
  have ht : (scale r-d)*a + (scale r-d)*b ≤ (scale r-(d+1))*(U.card*W.card) := by
    have hz := congrArg ((scale r-d)*·) hsum
    change (scale r-d)*(a+b+A.card*B.card) = _ at hz
    rw [Nat.left_distrib,Nat.left_distrib] at hz
    have he : (scale r-d)*(U.card*W.card) =
        (scale r-(d+1))*(U.card*W.card) + U.card*W.card := by
      rw [← Nat.succ_mul,show (scale r-(d+1)).succ = scale r-d by omega]
    omega
  have hf : (scale r-d)*a/scale r + (scale r-d)*b/scale r ≤ (scale r-(d+1))*(U.card*W.card)/scale r :=
    Nat.div_add_div_le_add_div.trans (Nat.div_le_div_right ht)
  have ht' := room d n f
  have htax : 2*f*width n+2*n+1 ≤ tax n f := by unfold tax; omega
  unfold budget
  unfold a b at hf
  rw [pow_succ, Nat.mul_right_comm (3^d) 3]
  omega

end FixedStretch.Rectangle
