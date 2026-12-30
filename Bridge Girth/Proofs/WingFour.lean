import WingBoard
set_option autoImplicit false
namespace Bridge.Clean.Wing
variable {P Q V W : Type} {E : Edge P V} {A : P → P → Prop}
  {F : Edge Q W} {B : Q → Q → Prop} {f : Q → P} {g : W → V}
  {m : Nat} {r : Q} {v : Nat → W} {e : Nat → Q} {o : Bool}
  {s : Rows P V} {ps : List P} {vs : List V}

/-- In the first problematic ordered case the entire pattern is forced. -/
theorem rectangle (D : Data E s ps vs) (mo : Mode o A)
    (free : Free E A 4) (ref : Refinement E A F B f g)
    (w : Witness F B r m v e) (limit : m+1≤4) :
    m=3 ∧ f (e 0)=f (e 2) ∧ f (e 1)≠f (e 0) ∧ f r≠f (e 0) ∧ f r≠f (e 1) ∧
    E (f (e 0)) (g (v 2)) (g (v 3)) ∧ E (f (e 0)) (g (v 3)) (g (v 0)) ∧
    E (f (e 0)) (g (v 0)) (g (v 1)) ∧ E (f (e 1)) (g (v 1)) (g (v 2)) ∧
    E (f r) (g (v 0)) (g (v 3)) := by
  obtain ⟨i,j,a,b,c,d⟩ := fold D.sys.orders free ref w limit
  rw [show i=0 by omega,show j=2 by omega] at c d
  have size : m=3 := by omega
  subst m
  have l := ref.maps (w.step 2 (by decide))
  have h := ref.maps (w.step 0 (by decide))
  have mid := ref.maps (w.step 1 (by decide))
  have endp := ref.maps w.river
  rw [←c] at l d
  have all := D.sys.trans l (D.sys.trans d h)
  refine ⟨rfl,c,?_,?_,?_,l,d,h,mid,endp⟩
  · intro same
    rw [same] at mid
    exact D.sys.irr (D.sys.trans mid all)
  · intro same
    rw [same] at endp
    exact D.sys.irr (D.sys.trans endp d)
  intro same
  rw [same] at endp
  have neq : f (e 1)≠f (e 0) := by
    intro eq;rw [eq] at mid;exact D.sys.irr (D.sys.trans mid all)
  have ne : g (v 0)≠g (v 1) := by
    intro eq;rw [eq] at h;exact D.sys.irr h
  have force := (D.sys.total (D.sys.support endp).1 (D.sys.support mid).1 ne).resolve_left
    (fun up => neq (owner D mo free (by decide) up h))
  have apart := w.diff 1 (by decide)
  rcases ref.blocks apart same.symm (w.step 1 (by decide)) w.river with z|z
  · rw [same] at z
    have turn := D.sys.trans z endp
    exact neq (owner D mo free (by decide) turn l)
  rw [same] at z
  exact D.sys.irr (D.sys.trans force (D.sys.trans endp z))

end Bridge.Clean.Wing
