import DirectedFlowCutGap.WidthShortSearch

/-! An executable check of local width two. Cache one closure before
testing triples of strict successors at each source. -/
namespace DirectedFlowCutGap.ReachWidthCheck
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalExactEdgeOracle (Edge)
open LocalReachWidth (Width Strict)
open ForbiddenReduction (input reaches_iff)
open ForbiddenReach (keep)
open ProtectedForest (Goes)
variable {n : ℕ}

def obstruction (r : Fin n → Fin n → Bool) (s x y z : Fin n) : Bool :=
  let later := fun t => r s t && !(r t s)
  let apart := fun i j => !(r i j) && !(r j i)
  later x && later y && later z && apart x y && apart x z && apart y z

def check (A : Adjacency n) (B : Finset (Edge n)) : Bool :=
  let M := (ClosedShortcutMatrix.run (input A B)).1
  let r := fun (s t : Fin n) => decide (s = t) || M[s.val][t.val]
  decide (∀ s x y z, obstruction r s x y z = false)

def Bad (F : Digraph (Fin n)) (s x y z : Fin n) :=
  Strict F s x ∧ Strict F s y ∧ Strict F s z ∧
  (¬ Goes F x y ∧ ¬ Goes F y x) ∧ (¬ Goes F x z ∧ ¬ Goes F z x) ∧
  (¬ Goes F y z ∧ ¬ Goes F z y)

theorem characterize (F : Digraph (Fin n)) :
    Width F 2 ↔ ∀ s x y z, ¬ Bad F s x y z := by
  constructor
  · rintro width s x y z ⟨sx,sy,sz,⟨xy,yx⟩,⟨xz,zx⟩,yz,zy⟩
    have ne {a b : Fin n} (h : ¬ Goes F a b) : a ≠ b := by
      rintro rfl
      exact h ⟨.refl _⟩
    have upper : ({x,y,z} : Finset _).card ≤ 2 := by
      apply width s
      · intro t ht
        simp only [Finset.mem_insert,Finset.mem_singleton] at ht
        rcases ht with rfl|rfl|rfl <;> assumption
      · intro t ht u hu diff
        simp only [Finset.mem_insert,Finset.mem_singleton] at ht hu
        rcases ht with rfl|rfl|rfl <;> rcases hu with rfl|rfl|rfl <;> first | assumption | contradiction
    exact upper.not_gt (Finset.two_lt_card_iff.mpr
      ⟨x,y,z,by simp,by simp,by simp,ne xy,ne xz,ne yz⟩)
  · intro clear s S strict anti
    by_contra! many
    obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := Finset.two_lt_card_iff.mp many
    exact clear s x y z ⟨strict x hx,strict y hy,strict z hz,
      ⟨anti x hx y hy xy,anti y hy x hx xy.symm⟩,
      ⟨anti x hx z hz xz,anti z hz x hx xz.symm⟩,
      anti y hy z hz yz,anti z hz y hy yz.symm⟩

theorem exact_check (A : Adjacency n) (B : Finset (Edge n)) :
    check A B = true ↔ Width (keep (graph A) B) 2 := by
  let r := fun s t => ForbiddenReduction.reaches A B (s,t)
  have ok (s t : Fin n) : r s t = true ↔ Goes (keep (graph A) B) s t := reaches_iff A B s t
  have no (s t : Fin n) : r s t = false ↔ ¬ Goes (keep (graph A) B) s t := by
    rw [← ok,Bool.not_eq_true]
  change decide (∀ s x y z, obstruction r s x y z = false) = true ↔ _
  rw [decide_eq_true_eq,characterize]
  refine forall_congr' fun s => forall_congr' fun x => forall_congr' fun y => forall_congr' fun z => ?_
  rw [← Bool.not_eq_true]
  simp only [obstruction,Bool.and_eq_true,Bool.not_eq_true',ok,no,Bad,Strict,and_assoc]

end DirectedFlowCutGap.ReachWidthCheck
