import PackColumns
namespace GraphRegularity.Gate.Pack
open Addr Machine PositiveSelector NotesBridge SelectorRun Cost
variable {n b w k l : ℕ} {A : QMat n} {d : Fin n → ℕ} {r : Bank} {a c : Cmd}
open LP
variable {g : Guess n}
def goal := coords (fun _ => zero) (getM .i .j)
theorem goalT (h : Loop n r) (ha : LP.Input A b) :
    Emit A d (Wd n b) r goal (length n b) ((coordinates n).map (obj A)) :=
  columns h _ _ _ (fun _ _ _ ht _ _ => (c0 ht).mono (enough n _))
    (fun _ _ _ ht u v _ => (objective ht u v ha).mono (enough n _))
def anchor (a : Bool) := coords (fun t => if t = a then choose .i .p one zero else zero) zero
def mass (a : Bool) := coords (fun t => if t = a then getV 0 .i else zero) zero
def bound (a u : Bool) :=
  coords (fun t => if t = a then choose .i .p (if u then one else neg) zero else zero) zero
theorem anchorT (h : Loop n r) (g : Guess n) (a : Bool)
    (hp : r .p = (if a then g.i else g.j).val) :
    Emit A d (Wd n b) r (anchor a) (length n b)
      ((coordinates n).map (WS.cell d g (.inr (.inr (a,true))))) := by
  apply columns h
  · intro t u i ht hi same
    have f : Ref t .p (if a then g.i else g.j) := ⟨same.1.symm.trans hp,by decide,by decide⟩
    by_cases p : u = a
    · subst u
      simp only [WS.cell,basis,Sum.inl.injEq,Prod.mk.injEq,true_and,↓reduceIte]
      exact (Atom.cond ht hi f (c1 ht) (c0 ht)).mono (more _ _)
    · simp only [WS.cell,basis,Sum.inl.injEq,Prod.mk.injEq,p,false_and,↓reduceIte]
      exact (c0 ht).mono (enough n _)
  · intro t i j ht _ _ _
    exact (c0 ht).mono (enough n _)
theorem massT (h : Loop n r) (g : Guess n) (a : Bool) (hd : W d ≤ b) :
    Emit A d (Wd n b) r (mass a) (length n b)
      ((coordinates n).map (WS.cell d g (.inr (.inr (a,false))))) := by
  apply columns h
  · intro t u i ht hi _
    by_cases p : u = a
    · simp only [WS.cell,Sum.elim_inl,p,↓reduceIte]
      exact (weight ht hi hd).mono (enough n _)
    · simp only [WS.cell,Sum.elim_inl,p,↓reduceIte]
      exact (c0 ht).mono (enough n _)
  · intro t i j ht _ _ _
    exact (c0 ht).mono (enough n _)
theorem boundT (h : Loop n r) (g : Guess n) (a u : Bool) (j : Fin n) (hp : r .p = j.val) :
    Emit A d (Wd n b) r (bound a u) (length n b)
      ((coordinates n).map (WS.cell d g (.inl (a,u,j)))) := by
  apply columns h
  · intro t v i ht hi same
    have f : Ref t .p j := ⟨same.1.symm.trans hp,by decide,by decide⟩
    by_cases p : v = a
    · subst v
      simp only [WS.cell,Sum.inl.injEq,Prod.mk.injEq,true_and,↓reduceIte]
      cases u
      · exact (Atom.cond ht hi f (cm ht) (c0 ht)).mono (more _ _)
      · exact (Atom.cond ht hi f (c1 ht) (c0 ht)).mono (more _ _)
    · simp only [WS.cell,Sum.inl.injEq,Prod.mk.injEq,p,false_and,↓reduceIte]
      exact (c0 ht).mono (enough n _)
  · intro t i j ht _ _ _
    exact (c0 ht).mono (enough n _)
end GraphRegularity.Gate.Pack
