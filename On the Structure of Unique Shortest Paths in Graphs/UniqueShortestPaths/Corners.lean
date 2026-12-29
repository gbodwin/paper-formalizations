import UniqueShortestPaths.Match
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-! Polygon corners, kept separate even when labels repeat. The ordinary
side j starts at corner j and ends at corner j+1. The distinguished
closing side runs from the final corner to corner zero. -/
noncomputable section
namespace UniqueShortestPaths
open scoped Classical
variable {I V : Type*}

namespace Path
theorem nodes_count (p : Path V) : p.nodes.length = p.sides.length + 1 := by
  induction p <;> simp_all [nodes,sides]

def corner (p : Path V) (j : Fin (p.sides.length+1)) :=
  p.nodes.get (j.cast p.nodes_count.symm)

@[simp] theorem corner_zero (p : Path V) : p.corner 0 = p.source := by
  cases p <;> rfl

@[simp] theorem corner_last (p : Path V) : p.corner (Fin.last _) = p.target := by
  induction p with
  | last => rfl
  | step a p ih => exact ih

theorem endpoints (p : Path V) (j : Fin p.sides.length) :
    (p.corner j.castSucc, p.corner j.succ) = p.sides.get j := by
  induction p with
  | last => exact Fin.elim0 j
  | step a p ih =>
    change Fin (p.sides.length + 1) at j
    cases j using Fin.cases with
    | zero => exact Prod.ext rfl (corner_zero p)
    | succ j => exact ih j

theorem corner_list (p : Path V) : List.ofFn p.corner = p.nodes := by
  apply List.ext_getElem
  · simp [nodes_count]
  intros
  rw [List.getElem_ofFn]; rfl

end Path

abbrev Corner (P : I → Path V) := Σ i, Fin ((P i).sides.length+1)
abbrev Dart (P : I → Path V) := I ⊕ Side P

def optionDart (P : I → Path V) :
    Dart P ≃ (Σ i, Option (Fin (P i).sides.length)) where
  toFun
    | .inl i => ⟨i,none⟩
    | .inr s => ⟨s.1,some s.2⟩
  invFun
    | ⟨i,none⟩ => .inl i
    | ⟨i,some j⟩ => .inr ⟨i,j⟩
  left_inv := by rintro (i|⟨i,j⟩) <;> rfl
  right_inv := by rintro ⟨i,_|j⟩ <;> rfl

def foot (P : I → Path V) : Dart P ≃ Corner P :=
  (optionDart P).trans (Equiv.sigmaCongrRight (fun _ => finSuccEquivLast.symm))
def tip (P : I → Path V) : Dart P ≃ Corner P :=
  (optionDart P).trans (Equiv.sigmaCongrRight (fun _ => (finSuccEquiv _).symm))
def color (P : I → Path V) (x : Corner P) := (P x.1).corner x.2

theorem foot_close (P : I → Path V) (i : I) :
    foot P (.inl i) = ⟨i,Fin.last _⟩ := by simp [foot,optionDart]
theorem tip_close (P : I → Path V) (i : I) : tip P (.inl i) = ⟨i,0⟩ := rfl
theorem foot_ordinary (P : I → Path V) (s : Side P) :
    foot P (.inr s) = ⟨s.1,s.2.castSucc⟩ := by simp [foot,optionDart]
theorem tip_ordinary (P : I → Path V) (s : Side P) :
    tip P (.inr s) = ⟨s.1,s.2.succ⟩ := rfl

namespace Pairing
variable {P Q : I → Path V}

def glue (b : Pairing P Q) : Dart P ≃ Dart Q := Equiv.sumCongr (Equiv.refl _) b.matchSide
def outMap (b : Pairing P Q) : Corner P ≃ Corner Q :=
  (foot P).symm.trans (b.glue.trans (foot Q))
def inMap (b : Pairing P Q) : Corner P ≃ Corner Q :=
  (tip P).symm.trans (b.glue.trans (tip Q))

theorem glue_labels (b : Pairing P Q) (d : Dart P) :
    (color P (foot P d), color P (tip P d)) =
    (color Q (foot Q (b.glue d)), color Q (tip Q (b.glue d))) := by
  cases d with
  | inl i =>
    rw [show b.glue (.inl i) = .inl i from rfl,foot_close,tip_close,foot_close,tip_close]
    simp [color,b.start,b.finish]
  | inr s =>
    rw [show b.glue (.inr s) = .inr (b.matchSide s) from rfl,
      foot_ordinary,tip_ordinary,foot_ordinary,tip_ordinary]
    simp only [color,Path.endpoints]
    exact b.same s

theorem out_label (b : Pairing P Q) (x : Corner P) : color Q (b.outMap x) = color P x := by
  simpa [outMap] using (Prod.mk.inj (b.glue_labels ((foot P).symm x))).1.symm

theorem in_label (b : Pairing P Q) (x : Corner P) : color Q (b.inMap x) = color P x := by
  simpa [inMap] using (Prod.mk.inj (b.glue_labels ((tip P).symm x))).2.symm

end Pairing
end UniqueShortestPaths
