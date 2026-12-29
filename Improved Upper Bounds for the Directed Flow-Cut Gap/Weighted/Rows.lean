import Weighted.Rounding
namespace Directed.Weighted
open Finset
variable {I J Z K : Type}
inductive Term (I J Z : Type)
| zero | one | weight (i : I) | label (j : J) (x : Z)

abbrev Row (I J Z : Type) := Term I J Z × Term I J Z × Term I J Z
abbrev Index (I J Z : Type) := (I × Bool) ⊕ J × (Unit ⊕ (Z × Bool) ⊕ (Z × Z))
abbrev Column (I J Z : Type) := I ⊕ J × Z

def column (p : Z → Option I) (x : Z) : Term I J Z :=
  match p x with
  | none => .zero
  | some i => .weight i

def matrix [DecidableEq Z] (H : Z → Z → Prop) [DecidableRel H]
    (p : Z → Option I) (a b : J → Z) : Index I J Z → Row I J Z
  | .inl (i,false) => (.zero,.weight i,.zero)
  | .inl (i,true) => (.weight i,.one,.zero)
  | .inr (j,.inl _) => (.one,.label j (b j),.zero)
  | .inr (j,.inr (.inl (x,false))) => (.zero,.label j x,.zero)
  | .inr (j,.inr (.inl (x,true))) =>
    (.label j x,if x = a j ∨ H (a j) x then .zero else .one,.zero)
  | .inr (j,.inr (.inr (x,y))) =>
    if H x y then (.label j y,.label j x,column p x) else (.zero,.zero,.zero)

theorem dimensions (I J Z : Type) [Fintype I] [Fintype J] [Fintype Z] :
    let i := Fintype.card I
    let j := Fintype.card J
    let z := Fintype.card Z
    Fintype.card (Column I J Z) = i+j*z ∧
    Fintype.card (Index I J Z) = 2*i+j*(1+2*z+z*z) := by
  simp [Column,Index,mul_comm,add_assoc]

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]
def Term.get (w : I → K) (d : J → Z → K) : Term I J Z → K
  | .zero => 0
  | .one => 1
  | .weight i => w i
  | .label j x => d j x
def Holds (M : Index I J Z → Row I J Z) (w : I → K) (d : J → Z → K) :=
  ∀ i, (M i).1.get w d ≤ (M i).2.1.get w d + (M i).2.2.get w d
def lift (p : Z → Option I) (w : I → K) (x : Z) := (p x).elim 0 w
def Box (w : I → K) := (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ 1)
theorem lifted {w : I → K} (hw : Box w) (p : Z → Option I) : Box (lift p w) := by
  constructor <;> intro i <;> unfold lift <;> cases p i
  · exact le_refl _
  · exact hw.1 _
  · exact zero_le_one
  · exact hw.2 _

variable [Fintype Z] [LinearOrder Z] (H : Z → Z → Prop) [DecidableRel H]
  (p : Z → Option I) (a b : J → Z) (w : I → K) (d : J → Z → K)
omit [Fintype Z] [LinearOrder Z] [IsStrictOrderedRing K] [LinearOrder K] in
theorem read_column (x : Z) : (column p x).get w d = lift p w x := by
  unfold column lift; cases p x <;> rfl

theorem interpret :
    Holds (matrix H p a b) w d ↔ Box w ∧
    ∀ j, Potential.Shape H univ (a j) (b j) (1/4) (lift p w) (d j) := by
  constructor
  · intro z
    have h : Box w := ⟨fun i => by simpa [matrix,Term.get] using z (.inl (i,false)),
      fun i => by simpa [matrix,Term.get] using z (.inl (i,true))⟩
    refine ⟨h,fun j => ⟨(lifted h p).1,?_,?_,?_,?_,?_⟩⟩
    · intro i
      rw [show (4:K)*(1/4) = 1 by norm_num]
      exact (lifted h p).2 _
    · intro x
      simpa [matrix,Term.get] using z (.inr (j,.inr (.inl (x,false))))
    · intro x
      have o := z (.inr (j,.inr (.inl (x,true))))
      by_cases e : x=a j ∨ H (a j) x <;> simpa [matrix,Term.get,Potential.limit,e] using o
    · intro x y _ e
      rw [← read_column p w d x]
      simpa only [matrix,ite_eq_left e] using! z (.inr (j,.inr (.inr (x,y))))
    · simpa [matrix,Term.get] using z (.inr (j,.inl ()))
  rintro ⟨h,z⟩ (⟨i,_|_⟩|⟨j,_|⟨x,_|_⟩|⟨x,y⟩⟩)
  · simpa [matrix,Term.get] using h.1 i
  · simpa [matrix,Term.get] using h.2 i
  · simpa [matrix,Term.get] using (z j).last
  · simpa [matrix,Term.get] using (z j).nn x
  · by_cases e : x=a j ∨ H (a j) x <;>
      simpa [matrix,Term.get,Potential.limit,e] using (z j).start x
  by_cases e : H x y
  · have h0 := (z j).arc x y (mem_univ _) e
    rw [← read_column p w d x] at h0
    simpa only [matrix,ite_eq_left e] using! h0
  simp [matrix,e,Term.get]

theorem project :
    (∃ d, Holds (matrix H p a b) w d) ↔ Box w ∧ ∀ j, Far H (lift p w) (a j) (b j) := by
  have r : Potential.restore univ (lift p w) = lift p w := by ext; simp [Potential.restore]
  constructor
  · rintro ⟨d,u⟩
    obtain ⟨h,z⟩ := (interpret H p a b w d).mp u
    exact ⟨h,fun j => r ▸ (z j).project.far⟩
  rintro ⟨h,z⟩
  have g (j) : Potential.Cover H univ (a j) (b j) (1/4) (lift p w) := by
    refine ⟨(lifted h p).1,?_,by rw [r]; exact z j⟩
    rw [show (4:K)*(1/4)=1 by norm_num]
    exact (lifted h p).2
  exact ⟨_,(interpret H p a b w _).mpr ⟨h,fun j => (g j).extend⟩⟩
end Directed.Weighted
