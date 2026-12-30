import First36
set_option autoImplicit false
open Hierarchy Hierarchy.Upper
namespace Uniform36
variable {V : Type} {G S : Graph V} {R d a b t : ℕ} {x y : V}

def Paid (G S : Graph V) (R a d : ℕ) :=
  ∀ x y, Walk G.adj x y d → ∃ e, Near S x y (d+e) ∧ R*e ≤ a*d

theorem repeatBlocks (pos : 0 < t)
    (block : ∀ n, t ≤ n → n ≤ b → Paid G S R a n)
    (overlap : 2*t ≤ b+1) (lo : t ≤ d) : Paid G S R a d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases small : d ≤ b
    · exact block d lo small
    intro u v w
    obtain ⟨z,l,r⟩ := divide w t lo
    obtain ⟨e,p,h⟩ := block t le_rfl (by omega) u z l
    obtain ⟨f,q,k⟩ := ih (d-t) (by omega) (by omega) z v r
    refine ⟨e+f,(p.trans q).weaken (by omega),?_⟩
    rw [Nat.mul_add]
    have := Nat.mul_le_mul_left a (show t+(d-t) ≤ d by omega)
    rw [Nat.mul_add] at this
    omega

theorem Free.double (T : Free G S 2 R) (hr : 100000 ≤ R)
    (lo : R^2 ≤ d) (hi : d ≤ 2*R^2) : Paid G S R 8 d := by
  intro x y path
  obtain ⟨f,rfl,rfl,w⟩ := line path
  by_contra! bad
  obtain ⟨h,c,hh,t⟩ := spacing hr lo hi
  obtain ⟨p,s⟩ := failures (S := S) (f := f) (h := h) (d := d)
    (fun g => (bad _ g).not_ge (by linarith only [c]))
  apply t.not_ge
  apply tally s
  intro i ih
  have l := T.gap w s (show i < 2*h by omega)
  obtain ⟨z,hz,g⟩ := T.gap w s (show i+h < 2*h by omega)
  have r := s.lt (i+h) (by omega)
  have a := (AdjNear (G := G) (G.symm (w _ r))).trans (g.lift T.sub)
  have q := T.forest 2 (by decide) (by decide) _ z _ hz a
  have m := s.mono i (i+h) (by omega) (by omega)
  have u := piece f w (show p i ≤ p (i+h)+1 by omega) r
  by_contra! low
  have v := T.cross hr hh l q u (T.inside hr hi w s bad hh ih) (by omega)
  exact s.bad (i+h) (by omega) (((s.good i (by omega)).trans v).weaken (by omega))

theorem Free.two (T : Free G S 2 R) (hr : 100000 ≤ R) (lo : R^2 ≤ d) :
    Paid G S R 8 d :=
  repeatBlocks (by positivity : 0 < R^2) (fun _ a b => T.double hr a b) (by omega) lo
end Uniform36
