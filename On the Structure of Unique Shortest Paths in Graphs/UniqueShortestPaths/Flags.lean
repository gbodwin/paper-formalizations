import UniqueShortestPaths.Atlas

/-! Flags of a checkerboard gluing. The coordinate order is face center,
edge midpoint, vertex. A false bit selects the foot and a true bit the tip.
The ordered triangle orientation is reversed on gray and on tip flags. -/
noncomputable section
namespace UniqueShortestPaths.Pairing
open Surface Topology Set
open scoped Classical
variable {J V : Type*} {P Q : J → Path V}

abbrev Both (P Q : J → Path V) := Dart P ⊕ Dart Q
abbrev Flag (P Q : J → Path V) := Both P Q × Bool
def base (P Q : J → Path V) := Equiv.sumCongr (foot P) (foot Q)
def endPt (P Q : J → Path V) := Equiv.sumCongr (tip P) (tip Q)

variable (b : Pairing P Q)
def mate : Both P Q → Both P Q := Sum.elim (Sum.inr ∘ b.glue) (Sum.inl ∘ b.glue.symm)

def adjacent : Surface.Axis → Flag P Q → Flag P Q
  | 0, (d,t) => (b.mate d,t)
  | 1, (d,false) => ((endPt P Q).symm (base P Q d),true)
  | 1, (d,true) => ((base P Q).symm (endPt P Q d),false)
  | 2, (d,t) => (d,!t)

theorem reverse (i : Surface.Axis) : Function.Involutive (b.adjacent i) := by
  rintro ⟨d,t⟩
  fin_cases i
  · cases d <;> simp [adjacent,mate]
  · cases t <;> simp [adjacent]
  simp [adjacent]

def orientation (f : Flag P Q) : Bool := xor f.1.isRight f.2

theorem opposite (i : Surface.Axis) (f : Flag P Q) :
    orientation (b.adjacent i f) = !(orientation f) := by
  rcases f with ⟨d|d,_|_⟩ <;> fin_cases i <;> rfl

def scheme : Surface.Scheme (Flag P Q) where
  cross i := Function.Involutive.toPerm _ (b.reverse i)
  twice := b.reverse
  sign := orientation
  flip := b.opposite

def owner (d : Both P Q) : J ⊕ J :=
  Sum.map Sigma.fst Sigma.fst (base P Q d)

theorem owner_end (d : Both P Q) :
    owner d = Sum.map Sigma.fst Sigma.fst (endPt P Q d) := by
  rcases d with (i|s)|(i|s) <;> simp [owner,base,endPt,foot_close,foot_ordinary,tip_close,tip_ordinary]

def homeFlag : J ⊕ J → Flag P Q
  | .inl i => (.inl (.inl i),false)
  | .inr i => (.inr (.inl i),false)

theorem walk (R : J → Path V) (A : Dart R → Prop)
    (h : ∀ d, A d ↔ A ((foot R).symm (tip R d))) (d : Dart R) :
    A d ↔ A (.inl (foot R d).1) := by
  have hs (i : J) (k : Fin ((R i).sides.length + 1)) :
      A ((foot R).symm ⟨i,k⟩) ↔ A (.inl i) := by
    induction k using Fin.induction with
    | zero => exact (h (.inl i)).symm
    | succ j ih =>
      exact (h (.inr ⟨i,j⟩)).symm.trans (by
        rw [← show (foot R).symm ⟨i,j.castSucc⟩ = .inr ⟨i,j⟩ from
          (foot R).symm_apply_eq.mpr (foot_ordinary R ⟨i,j⟩).symm]
        exact ih)
  simpa using hs (foot R d).1 (foot R d).2

theorem face_constant (A : Flag P Q → Prop)
    (h1 : ∀ f, A f ↔ A (b.adjacent 1 f)) (h2 : ∀ f, A f ↔ A (b.adjacent 2 f))
    (f : Flag P Q) : A f ↔ A (homeFlag (owner f.1)) := by
  have h (d : Both P Q) : A (d,false) ↔ A ((base P Q).symm (endPt P Q d),false) :=
    (h2 (d,false)).trans (h1 (d,true))
  have hh (d : Both P Q) : A (d,false) ↔ A (homeFlag (owner d)) := by
    cases d with
    | inl d => exact walk P (fun e => A (.inl e,false)) (fun e => h (.inl e)) d
    | inr d => exact walk Q (fun e => A (.inr e,false)) (fun e => h (.inr e)) d
  rcases f with ⟨d,_|_⟩
  · exact hh d
  exact (h2 (d,true)).trans (hh d)

end UniqueShortestPaths.Pairing
