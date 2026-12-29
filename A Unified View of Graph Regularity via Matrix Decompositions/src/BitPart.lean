import BitClasses
namespace GraphRegularity.Occ.Stack
open GraphRegularity.RefineRun

variable {n : ℕ}
def code (P : Part (Fin n)) := (List.finRange P.k).map fun a =>
  (List.finRange n).map fun j => decide (P.f j = a)

def repNames (D : Fin n × Fin n → Bool) := (labels (Equiv.refl (Fin n)) D).1
def partition (D : Fin n × Fin n → Bool) :=
  (compact (Equiv.refl (Fin n)) (repNames D)).1

theorem columns (x : Fin n → ℕ) :
    code (compact (Equiv.refl (Fin n)) x).1 = classes x := by
  let ys := (unique (raw (Equiv.refl (Fin n)) x)).1
  have d : ys.Nodup := by unfold ys; rw [unique_eq]; exact List.nodup_dedup _
  have u : classes x = ys.map (mask (List.finRange n) x) := by
    unfold ys
    rw [unique_eq]
    rfl
  rw [u,← List.map_get_finRange ys,List.map_map]
  change (List.finRange ys.length).map (fun a =>
    (List.finRange n).map fun j => decide ((tab (Equiv.refl _) (label (Equiv.refl _) x)).1 j = a)) = _
  apply List.map_congr_left
  intro a _
  apply List.map_congr_left
  intro j _
  rw [tab_eq]
  simp only [Fin.ext_iff,label_eq]
  have mem : x j ∈ ys := (member _ _ _).mpr ⟨j,rfl⟩
  have h : ys.idxOf (x j) = a.val ↔ x j = ys.get a := by
    constructor
    · intro eq
      have z := List.idxOf_lt_length_iff.mpr mem
      exact (List.idxOf_get z).symm.trans (congrArg ys.get (Fin.ext eq))
    · intro eq
      exact (congrArg (ys.idxOf ·) eq).trans (List.get_idxOf d a)
  exact decide_eq_decide.mpr h

theorem partitionRun {I : Type} (D : Fin n × Fin n → Bool) (f : Fin n → I)
    (eq : ∀ p, D p = true ↔ f p.1 = f p.2) :
    step^[ticks n 1 n] (start (tape (inputRows D))) =
    ⟨.stop,[],[],1+n,0,tape (code (partition D)).reverse⟩ ∧
      ticks n 1 n ≤ 1+n*(3*n+3) := by
  refine ⟨?_,cap _ _ _ (by omega)⟩
  rw [partition,columns]
  exact classesRun D (repNames D) (fun i j =>
    (eq (i,j)).trans (labels_eq (Equiv.refl _) eq i j).symm)
end GraphRegularity.Occ.Stack
