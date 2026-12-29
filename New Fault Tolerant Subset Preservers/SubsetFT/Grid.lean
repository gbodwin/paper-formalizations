import SubsetFT.OrderGrid
namespace SubsetFT.Transfer
open Rect
variable {n k : Nat}

namespace Hard
open Label
variable {F : Hard n k} {i j h l : Fin k}


inductive Arc (F : Hard n k) : Label n k → Label n k → Prop
| lineStep (a : Nat) : Arc F (.line a) (.line (a+1))
| take (i : Fin k) : Arc F (.line (start i)) (.left i 0)
| along (i : Fin k) (a : Nat) : Arc F (.left i a) (.left i (a+1))
| enter (i : Fin k) : Arc F (.left i (L i)) (.base (F.s i))
| old {u v : Fin n} : F.G u v → Arc F (.base u) (.base v)
| leave (j : Fin k) : Arc F (.base (F.t j)) (.right j 0)
| back (j : Fin k) (a : Nat) : Arc F (.right j a) (.right j (a+1))
| land (i j : Fin k) : Arc F (.right j (F.R i j)) (.line (F.out i j))

def labels (n k : Nat) : List (Label n k) :=
  (List.finRange n).map base ++ (List.range (last k+1)).map line ++
    (cross (List.finRange k) (List.range (8*(k*k)+1))).map (fun z => left z.1 z.2) ++
    (cross (List.finRange k) (List.range (8*(k*k)+1))).map (fun z => right z.1 z.2)

theorem size : (labels n k).length = n+(last k+1)+k*(8*(k*k)+1)+k*(8*(k*k)+1) := by
  simp [labels,cross_len,Nat.add_assoc]

def codec (n k : Nat) : Code (Label n k) := ⟨labels n k,by rw [size];omega⟩
abbrev key (a : Label n k) := (codec n k).key a
abbrev net (F : Hard n k) := (codec n k).graph F.Arc
abbrev damaged (F : Hard n k) (i j : Fin k) :=
  (codec n k).avoid F.Arc (line (F.fail i j))
theorem base_in (v : Fin n) : base v ∈ (codec n k).nodes := by simp [codec,labels]
theorem line_in {a : Nat} (le : a ≤ last k) : line a ∈ (codec n k).nodes := by
  simp [codec,labels,show a < last k+1 by omega]
theorem left_in (i : Fin k) {a : Nat} (le : a ≤ L i) : left i a ∈ (codec n k).nodes := by
  have := lbound i
  simp [codec,labels,cross_mem,show a < 8*(k*k)+1 by omega]
theorem right_in (F : Hard n k) (i j : Fin k) {a : Nat} (le : a ≤ F.R i j) :
    right j a ∈ (codec n k).nodes := by
  have := F.rbound i j
  simp [codec,labels,cross_mem,show a < 8*(k*k)+1 by omega]
theorem fail_in (F : Hard n k) (i j : Fin k) : line (F.fail i j) ∈ (codec n k).nodes := by
  have := F.last_le i j
  unfold out at this
  exact line_in (by unfold fail;omega)

abbrev source (n k : Nat) := key (n := n) (k := k) (line 0)
abbrev target (n k : Nat) := key (n := n) (k := k) (line (last k))

theorem alongLine {a b m : Nat} (q : Walk (F.damaged i j) (unit _) (source n k) (key (line a)) m)
    (ab : a ≤ b) (lastB : b ≤ last k) (safe : b < F.fail i j ∨ F.fail i j < a) :
    Walk (F.damaged i j) (unit _) (source n k) (key (line b)) (m+(b-a)) := by
  apply Code.chain (fun i => key (line i)) q ab
  intro z l h
  exact Code.link (F.fail_in i j) (line_in (by omega)) (line_in (by omega))
    (by simp only [ne_eq,line.injEq];omega) (by simp only [ne_eq,line.injEq];omega) (.lineStep _)

theorem path (F : Hard n k) (i j : Fin k) :
    Walk (F.damaged i j) (unit _) (source n k) (target n k) (F.limit i j) := by
  have f := F.fail_in i j
  have bound := F.last_le i j
  have pre : start i < F.fail i j := by unfold fail slot;omega
  have post : F.fail i j < F.out i j := by unfold fail out;omega
  have w := alongLine (F := F) (i := i) (j := j) (a := 0) .nil
    (Nat.zero_le (start i)) (by omega) (.inl pre)
  have a := Walk.step w (Code.link (R := F.Arc) f (line_in (a := start i) (by omega)) (left_in i (Nat.zero_le _))
    (by simp only [ne_eq,line.injEq];omega) (by simp) (.take i))
  have b := Code.chain (fun z => key (left i z)) a (Nat.zero_le (L i))
    (fun _ _ h => Code.link f (left_in i (by omega)) (left_in i h) (by simp) (by simp) (.along _ _))
  have c := Walk.step b (Code.link (R := F.Arc) f (left_in i (Nat.le_refl _))
    (base_in _) (by simp) (by simp) (.enter i))
  have core := Code.embed (H := F.damaged i j) (fun v => key (base v))
    (fun _ _ e => Code.link f (base_in _) (base_in _) (by simp) (by simp) (.old e)) (F.opt i j).1
  have d := Walk.step (c.append core) (Code.link (R := F.Arc) f (base_in _)
    (right_in F i j (Nat.zero_le _)) (by simp) (by simp) (.leave j))
  have e := Code.chain (fun z => key (right j z)) d (Nat.zero_le (F.R i j))
    (fun _ _ h => Code.link f (right_in F i j (by omega)) (right_in F i j h)
      (by simp) (by simp) (.back _ _))
  have g := Walk.step e (Code.link (R := F.Arc) f (right_in F i j (Nat.le_refl _))
    (line_in bound) (by simp) (by simp only [ne_eq,line.injEq];omega) (.land i j))
  have r := alongLine g bound (Nat.le_refl _) (.inr post)
  simp only [unit,Nat.sub_zero,Nat.zero_add,R] at r
  unfold target
  refine (fun {d} (p : Walk (F.damaged i j) (unit _) (source n k) (key (line (last k))) d) (e : d = F.limit i j) => e ▸ p) r ?_
  unfold limit
  have := addL i
  omega
end Hard
end SubsetFT.Transfer
