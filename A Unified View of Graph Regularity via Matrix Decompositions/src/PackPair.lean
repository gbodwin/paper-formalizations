import PackSimple
namespace GraphRegularity.Gate.Pack
open Addr Machine PositiveSelector NotesBridge SelectorRun Cost
variable {n b w k l : ℕ} {A : QMat n} {d : Fin n → ℕ} {r : Bank} {a c : Cmd}
open LP
def vec (z : Option Bool) (a : Bool) :=
  if z = some a then choose .i (if a then .p else .q) neg zero else zero
def zcol (z : Option Bool) := choose .i .p (choose .j .q
  (if z.isSome then one else neg) zero) zero
def pair (z : Option Bool) := coords (vec z) (zcol z)
theorem pairT (h : Loop n r) (g : Guess n) (z : Option Bool) (p q : Fin n)
    (hp : r .p = p.val) (hq : r .q = q.val) :
    Emit A d (Wd n b) r (pair z) (length n b)
      ((coordinates n).map (WS.cell d g (.inr (.inl (z,p,q))))) := by
  apply columns h
  · intro t u i ht hi same
    cases z with
    | none => exact (c0 ht).mono (enough n _)
    | some v =>
      by_cases e : v = u
      · subst v
        have f : Ref t (if u then .p else .q) (if u then p else q) := by
          cases u
          · exact ⟨same.2.symm.trans hq,by decide,by decide⟩
          · exact ⟨same.1.symm.trans hp,by decide,by decide⟩
        simp only [vec,WS.cell,Sum.inl.injEq,Prod.mk.injEq,true_and,↓reduceIte,reduceCtorEq]
        exact (Atom.cond ht hi f (cm ht) (c0 ht)).mono (more _ _)
      · simp only [vec,WS.cell,Sum.inl.injEq,Prod.mk.injEq,Option.some.injEq,e,
          Ne.symm e,false_and,↓reduceIte,reduceCtorEq]
        exact (c0 ht).mono (enough n _)
  · intro t i j ht hi hj same
    have f : Ref t .p p := ⟨same.1.symm.trans hp,by decide,by decide⟩
    have u : Ref t .q q := ⟨same.2.symm.trans hq,by decide,by decide⟩
    have s : Atom A d b t (if z.isSome then one else neg) (limit n (Wd n b))
        (if z.isSome then 1 else -1) := by
      cases z
      · exact cm ht
      · exact c1 ht
    have l := Atom.cond ht hi f (Atom.cond ht hj u s (c0 ht)) ((c0 ht).mono (more n _))
    cases z <;> simpa [Cell,zcol,WS.cell,← ite_and] using! l
end GraphRegularity.Gate.Pack
