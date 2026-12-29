import Directed.FairMin
noncomputable section
namespace Directed.Fair
open Finset

/-- Integral of an interval step function, ignoring values on a finite
set of endpoints. A derivation is an explicit finite interval partition. -/
inductive Integral (f : ℝ → ℝ) : ℝ → ℝ → ℝ → Prop where
  | flat {a b : ℝ} (c : ℝ) (h : a ≤ b) (e : ∀ t, a < t → t < b → f t = c) :
      Integral f a b ((b-a)*c)
  | glue {a b x y z : ℝ} (l : Integral f a x y) (r : Integral f x b z) :
      Integral f a b (y+z)

namespace Integral
variable {a b y z u : ℝ} {f : ℝ → ℝ}

theorem empty (a : ℝ) (f : ℝ → ℝ) : Integral f a a 0 := by
  simpa using flat (f:=f) 0 (le_refl a) (fun _ h k => (k.not_ge h.le).elim)

theorem order (i : Integral f a b z) : a ≤ b := by
  induction i with
  | flat _ h _ => exact h
  | glue _ _ l r => exact l.trans r

theorem cut (i : Integral f a b z) (l : a ≤ u) (r : u ≤ b) :
    ∃ x y, Integral f a u x ∧ Integral f u b y ∧ x+y = z := by
  induction i with
  | @flat a b c h e =>
    exact ⟨_,_,flat c l (fun t ht hu => e t ht (hu.trans_le r)),
      flat c r (fun t hu ht => e t (l.trans_lt hu) ht),by ring⟩
  | @glue a b m x y i j il ir =>
    rcases le_total u m with e|e
    · obtain ⟨p,q,hp,hq,h⟩ := il l e
      exact ⟨_,_,hp,glue hq j,by rw [← add_assoc,h]⟩
    · obtain ⟨p,q,hp,hq,h⟩ := ir e r
      exact ⟨_,_,glue i hp,hq,by rw [add_assoc,h]⟩

theorem constant (i : Integral f a b y) (c : ℝ) (e : ∀ t, a < t → t < b → f t = c) :
    y = (b-a)*c := by
  induction i with
  | @flat a b d h k =>
    rcases h.eq_or_lt with h|h
    · simp [h]
    · have hd : d = c := (k ((a+b)/2) (by linarith) (by linarith)).symm.trans
        (e _ (by linarith) (by linarith))
      rw [hd]
  | glue l r il ir =>
    rw [il (fun t h h' => e t h (h'.trans_le r.order)),ir (fun t h h' => e t (l.order.trans_lt h) h')]
    ring

theorem unique (i : Integral f a b y) (j : Integral f a b z) : y = z := by
  induction i generalizing z with
  | flat c _ e => exact (j.constant c e).symm
  | glue l r il ir =>
    obtain ⟨x,y,u,v,h⟩ := j.cut l.order r.order
    rw [il u,ir v,h]
end Integral
end Directed.Fair
