import Weighted66
set_option autoImplicit false
namespace Bridge.Clean.Quadratic
variable {q : Nat} [NeZero q] {x y : Fin q} {f g : Poly q}

-- Slots within a derivative block are arbitrary. Measure a forward span
-- from the start of the first block, unwrapping the circle there.
def InThird (x : Fin q) (f g : Poly q) :=
  if q=2 then slope f x=0 ∧ slope g x=0 else
    ∃ i j : Fin q, 3*((slope g x-slope f x).val*q+j.val)<3*i.val+q*q

theorem slots (x v d a : Fin q) :
    ∃ f : Poly q, (eval f x=v ∧ slope f x=d ∧ f.1=a) ∧
      ∀ g : Poly q, (eval g x=v ∧ slope g x=d ∧ g.1=a) → g=f := by
  let b := d-(a+a)*x
  let h : Poly q := (a,b,v-a*x*x-b*x)
  have t : eval h x=v ∧ slope h x=d ∧ h.1=a := by
    simp only [eval,slope,h,b]
    grind
  exact ⟨h,t,fun _ u => tie (u.1.trans t.1.symm) (u.2.1.trans t.2.1.symm)
    (u.2.2.trans t.2.2.symm)⟩

theorem short (p : Prime q) (w : InThird x f g) (ne : slope f x≠slope g x) :
    0<(slope g x-slope f x).val ∧ 2*(slope g x-slope f x).val<q := by
  have e : q≠2 := by
    intro e
    simp only [InThird,e,↓reduceIte] at w
    exact ne (w.1.trans w.2.symm)
  have o := odd p e
  have := p.1
  simp only [InThird,e,↓reduceIte] at w
  obtain ⟨i,j,w⟩ := w
  constructor
  · apply Nat.pos_of_ne_zero
    intro z
    have eq : slope g x-slope f x=0 := Fin.ext z
    grind
  apply Classical.byContradiction
  intro bad
  have m := Nat.mul_le_mul_right q (show q+1≤2*(slope g x-slope f x).val by omega)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at m
  have l := Nat.mul_le_mul_right q (show 3≤q by omega)
  omega

theorem arbitraryCuts (p : Prime q) (i : eval f x=eval g x) (j : eval f y=eval g y)
    (a : InThird x f g) (b : InThird y f g) (h : f≠g) : x=y := by
  apply Classical.byContradiction
  intro n
  obtain ⟨r,t⟩ := short p a (fun e => h (lemma12 p n i j e))
  obtain ⟨s,u⟩ := short p b (fun e => h (lemma12 p (Ne.symm n) j i e))
  have k := reverse p n i j
  have z : (slope g x-slope f x)+(slope g y-slope f y)=0 := by grind
  have v : ((slope g x-slope f x).val+(slope g y-slope f y).val)%q=0 :=
    congrArg Fin.val z
  rw [Nat.mod_eq_of_lt (by omega)] at v
  omega
end Bridge.Clean.Quadratic
