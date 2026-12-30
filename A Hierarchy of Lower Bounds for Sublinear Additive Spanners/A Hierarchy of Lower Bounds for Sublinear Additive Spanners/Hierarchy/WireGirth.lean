import Hierarchy.NoSmall
set_option autoImplicit false
namespace Hierarchy.High
open scoped Classical
open Upper Product
noncomputable section
variable {P Q V S X : Type} {d t r γ : ℕ}
variable {B : Block P Q V d t} {F : Track B.ask S X (r+1)} {hp : 0 < r*t}
variable {W : Finset (Node P V X r t)} 
abbrev net (B : Block P Q V d t) (F : Track B.ask S X (r+1)) (hp : 0 < r*t) :=
  (Product.build B F hp).masked (fun _ => True)

theorem inWire {w u : Wire P X r} {j : Fin (r*t+1)} {a : ℕ}
    (e : along B F u a = .inr (w,j)) : u = w ∧ a = j.val ∧ 0 < j.val ∧ j.val < r*t := by
  unfold along at e
  split at e
  · contradiction
  split at e
  · have h := Prod.mk.inj (Sum.inr.inj e)
    have he := congrArg Fin.val h.2
    exact ⟨h.1,he,by simp only at he;omega,by simp only at he;omega⟩
  contradiction

theorem around {w : Wire P X r} {j : Fin (r*t+1)} {v : Node P V X r t}
    (e : (net B F hp).adj (.inr (w,j)) v) :
    0 < j.val ∧ j.val < r*t ∧
      (v = along B F w (j.val-1) ∨ v = along B F w (j.val+1)) := by
  rcases e with e|e
  · have g : edges B F (.inr (w,j)) v := e.1
    generalize a : (Sum.inr (w,j) : Node P V X r t) = z at g
    cases g with
    | inner => contradiction
    | bridge u _ h =>
      obtain ⟨rfl,l,b,c⟩ := inWire a.symm
      exact ⟨b,c,Or.inr (by rw [l])⟩
  · have g : edges B F v (.inr (w,j)) := e.1
    generalize a : (Sum.inr (w,j) : Node P V X r t) = z at g
    cases g with
    | inner => contradiction
    | bridge u _ h =>
      obtain ⟨rfl,l,b,c⟩ := inWire a.symm
      exact ⟨b,c,Or.inl (by rw [← l,Nat.add_sub_cancel])⟩

theorem neighbors (h : Thick (net B F hp) W) {w : Wire P X r} {a : ℕ}
    (ha : 0 < a) (hb : a < r*t) (m : along B F w a ∈ W) :
    along B F w (a-1) ∈ W ∧ along B F w (a+1) ∈ W := by
  have e : along B F w a = .inr (w,⟨a,by omega⟩) := by simp [along,ha.ne',hb]
  rw [e] at m
  obtain ⟨x,mx,ex,nx⟩ := h _ m (along B F w (a+1))
  obtain ⟨y,my,ey,ny⟩ := h _ m (along B F w (a-1))
  exact ⟨((around ex).2.2.resolve_right nx) ▸ mx,((around ey).2.2.resolve_left ny) ▸ my⟩

theorem wire_size (h : Thick (net B F hp) W) {w : Wire P X r} {j : Fin (r*t+1)}
    (m : Sum.inr (w,j) ∈ W) : r*t-1 ≤ W.card := by
  obtain ⟨v,_,e,_⟩ := h _ m (.inr (w,j))
  obtain ⟨lo,hi,_⟩ := around e
  have here : along B F w j.val ∈ W := by simpa [along,lo.ne',hi] using m
  have down (n : ℕ) (l : n < j.val) : along B F w (j.val-n) ∈ W := by
    induction n with
    | zero => exact here
    | succ n ih =>
      rw [show j.val-(n+1) = j.val-n-1 by omega]
      exact (neighbors h (by omega) (by omega) (ih (by omega))).1
  have all (i : ℕ) (l : i+1 < r*t) : along B F w (i+1) ∈ W := by
    induction i with
    | zero => simpa [show j.val-(j.val-1) = 1 by omega] using down (j.val-1) (by omega)
    | succ i ih => exact (neighbors h (by omega) (by omega) (ih (by omega))).2
  let f (i : Fin (r*t-1)) : W := ⟨along B F w (i.val+1),all _ (by omega)⟩
  have inj : Function.Injective f := by
    intro a b eq
    have z := congrArg (fun x : W => height B x.val) eq
    simp only [f,height_along B F w (show a.val+1 ≤ r*t by omega),
      height_along B F w (show b.val+1 ≤ r*t by omega)] at z
    exact Fin.ext (by omega)
  simpa using Fintype.card_le_of_injective f inj

end
end Hierarchy.High
