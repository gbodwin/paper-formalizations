import RefineRunOracle
namespace GraphRegularity.Occ
open GraphRegularity.RefineRun GraphRegularity.Uniform
variable {V : Type} {n : ℕ}

/-- Compact indices. The proof of occupancy is erased. -/
structure Part (V : Type) where
  k : ℕ
  f : V → Fin k
  onto : Function.Surjective f

def Part.state [Nonempty V] (p : Part V) : State V :=
  ⟨Fin p.k,inferInstance,Nonempty.map p.f inferInstance,p.f⟩

theorem Part.size [Fintype V] (p : Part V) : p.k ≤ Fintype.card V := by
  simpa using Fintype.card_le_of_surjective p.f p.onto

def first (V : Type) [Nonempty V] : Part V :=
  ⟨1,fun _ => 0,fun y => by obtain ⟨v⟩ := ‹Nonempty V›; exact ⟨v,Subsingleton.elim _ _⟩⟩

def discrete (e : V ≃ Fin n) : Part V := ⟨n,e,e.surjective⟩

/-- Count the index comparisons, using the list length as the absent sentinel. -/
def index (a : ℕ) : List ℕ → Measured ℕ
  | [] => (0,0)
  | b::xs =>
    if a = b then (0,1)
    else
      let z := index a xs
      (z.1+1,z.2+1)

theorem index_eq (a : ℕ) (xs : List ℕ) :
    (index a xs).1 = xs.idxOf a ∧ (index a xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [index]
  | cons b xs ih =>
    by_cases h : a = b
    · simp [index,h]
    · simp [index,h,Ne.symm h,ih]

def unique : List ℕ → Measured (List ℕ)
  | [] => ([],0)
  | x::xs =>
    let t := unique xs
    let y := index x t.1
    (if y.1 < t.1.length then t.1 else x::t.1,t.2+y.2+1)

theorem unique_eq (xs : List ℕ) : (unique xs).1 = xs.dedup := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [unique]
    dsimp only
    rw [ih,(index_eq _ _).1,List.dedup_cons]
    simp [List.idxOf_lt_length_iff]

theorem unique_cost (xs : List ℕ) : (unique xs).2 ≤ xs.length^2 := by
  induction xs with
  | nil => simp [unique]
  | cons x xs ih =>
    have h := (index_eq x (unique xs).1).2
    rw [unique_eq] at h
    have k := List.dedup_sublist (l:=xs) |>.length_le
    rw [unique,List.length_cons]
    dsimp only
    rw [unique_eq]
    nlinarith

def raw (e : V ≃ Fin n) (x : V → ℕ) := (List.finRange n).map fun i => x (e.symm i)

theorem member (e : V ≃ Fin n) (x : V → ℕ) (a : ℕ) :
    a ∈ (unique (raw e x)).1 ↔ ∃ i, x i = a := by
  rw [unique_eq,List.mem_dedup,raw,List.mem_map]
  constructor
  · rintro ⟨j,_,hj⟩; exact ⟨e.symm j,hj⟩
  · rintro ⟨i,rfl⟩; exact ⟨e i,List.mem_finRange _,by simp⟩

def labelAt (x : V → ℕ) (ys : List ℕ) (cover : ∀ i, x i ∈ ys) (i : V) :
    Measured (Fin ys.length) :=
  let z := index (x i) ys
  (⟨z.1,by
    rw [show z.1 = _ from (index_eq _ _).1]
    exact List.idxOf_lt_length_iff.mpr (cover i)⟩,z.2+1)

abbrev label (e : V ≃ Fin n) (x : V → ℕ) :=
  labelAt x (unique (raw e x)).1 (fun i => (member e x _).mpr ⟨i,rfl⟩)

theorem label_eq (e : V ≃ Fin n) (x : V → ℕ) (i : V) :
    (label e x i).1.val = (unique (raw e x)).1.idxOf (x i) := (index_eq _ _).1

theorem label_onto (e : V ≃ Fin n) (x : V → ℕ) :
    Function.Surjective (fun i => (label e x i).1) := by
  intro a
  let ys := (unique (raw e x)).1
  have h : ys.Nodup := by unfold ys; rw [unique_eq]; exact List.nodup_dedup _
  obtain ⟨i,hi⟩ := (member e x _).mp (List.getElem_mem (l:=ys) a.isLt)
  refine ⟨i,Fin.ext ?_⟩
  rw [label_eq,hi]
  exact h.idxOf_getElem _ a.isLt

variable [Fintype V]
def compact (e : V ≃ Fin n) (x : V → ℕ) : Measured (Part V) :=
  let z := unique (raw e x)
  let t := tab e (labelAt x z.1 (fun i => (member e x _).mpr ⟨i,rfl⟩))
  (⟨z.1.length,t.1,by
    intro a
    obtain ⟨i,hi⟩ := label_onto e x a
    exact ⟨i,(tab_eq _ _ _).trans hi⟩⟩,2*n+z.2+t.2)

theorem compact_eq (e : V ≃ Fin n) (x : V → ℕ) (i j : V) :
    (compact e x).1.f i = (compact e x).1.f j ↔ x i = x j := by
  change (tab e (label e x)).1 i = (tab e (label e x)).1 j ↔ _
  rw [tab_eq,tab_eq,Fin.ext_iff,label_eq,label_eq]
  constructor
  · intro h
    let ys := (unique (raw e x)).1
    have hi : ys.idxOf (x i) < ys.length := List.idxOf_lt_length_iff.mpr ((member e x _).mpr ⟨i,rfl⟩)
    have hj : ys.idxOf (x j) < ys.length := List.idxOf_lt_length_iff.mpr ((member e x _).mpr ⟨j,rfl⟩)
    exact (List.getElem_idxOf hi).symm.trans
      ((congrArg ys.get (Fin.ext (a:=⟨_,hi⟩) (b:=⟨_,hj⟩) h)).trans (List.getElem_idxOf hj))
  · intro h; rw [h]
end GraphRegularity.Occ
