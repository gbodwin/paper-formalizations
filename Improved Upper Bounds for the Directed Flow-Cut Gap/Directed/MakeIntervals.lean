import Directed.MakeMin
namespace Directed.Maker
open Fair Finset

def divide (a : ℚ) : List ℚ → Code ℚ
  | [] => .emit a
  | b::l => .fork ((b-a)/(1-a)) (.emit a) (divide b l)

theorem divide_spec (a : ℚ) (l : List ℚ) (ha : a < 1)
    (order : (a::l).Pairwise (· < ·)) (hi : ∀ x ∈ l, x < 1) :
    (divide a l).ok ∧ (divide a l).depth ≤ l.length ∧
    ∀ (f : ℚ → ℝ) (g : ℝ → ℝ),
    (∀ (t : ℚ) (z : ℝ), a ≤ t → (t:ℝ) < z → z < 1 →
      (∀ b ∈ l, b ≤ t ∨ z < (b:ℝ)) → f t = g z) →
    Integral g a 1 ((1-(a:ℝ))*(divide a l).val f) := by
  induction l generalizing a with
  | nil =>
    refine ⟨trivial,le_rfl,fun f g e => ?_⟩
    exact Integral.flat _ (by exact_mod_cast ha.le) (fun z h k => (e a z le_rfl h k (by simp)).symm)
  | cons b l ih =>
    have ab := (List.pairwise_cons.mp order).1 b (by simp)
    have hb := hi b (by simp)
    obtain ⟨ok,d,i⟩ := ih b hb (List.pairwise_cons.mp order).2 (fun x hx => hi x (by simp [hx]))
    have pa := sub_pos.mpr ha
    refine ⟨⟨div_nonneg (sub_nonneg.mpr ab.le) pa.le,
      (div_le_one pa).mpr (by linarith),trivial,ok⟩,?_,?_⟩
    · simp [divide,Code.depth,d]
    intro f g e
    have br : (b:ℝ) < 1 := by exact_mod_cast hb
    have ar : (a:ℝ) < (b:ℝ) := by exact_mod_cast ab
    have left : Integral g a b (((b:ℝ)-a)*f a) := by
      apply Integral.flat _ ar.le
      intro z hz h
      symm
      apply e a z le_rfl hz (h.trans br)
      intro x hx
      apply Or.inr
      rcases List.mem_cons.mp hx with rfl|hx
      · exact h
      · exact h.trans (Rat.cast_lt.mpr ((List.pairwise_cons.mp (List.pairwise_cons.mp order).2).1 x hx))
    have right := i f g (by
      intro t z bt tz z1 h
      apply e t z (ab.le.trans bt) tz z1
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact Or.inl bt
      · exact h x hx)
    convert Integral.glue left right using 1
    rw [divide,Code.val,Code.val,Rat.cast_div,Rat.cast_sub,Rat.cast_sub,Rat.cast_one]
    have ane : 1-(a:ℝ) ≠ 0 := (sub_pos.mpr (ar.trans br)).ne'
    field_simp
    ring
end Directed.Maker
