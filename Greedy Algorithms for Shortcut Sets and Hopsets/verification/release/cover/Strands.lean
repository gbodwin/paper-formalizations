import Buffers
namespace ShortcutRAM.Components
variable {G : Net} {V : List ℕ} {f : Labels} {p q : Book} {x y z i j : ℕ} {xs ys : List ℕ}
variable {c : Config} {m t : Mem} {es ds : List Edge} {n k a b l : ℕ} {rev : Bool}
open Cmd E
variable {M : Pic} {u : State} {h k' : ℕ}

def side (rev : Bool) := if rev then 1 else 2
inductive Strand (rev : Bool) (B T : Labels) (k : ℕ) : ℕ → List ℕ → Prop
  | nil : Strand rev B T k 0 []
  | cons {j y : ℕ} {ys : List ℕ} : 0 < j → j ≤ k → B (2*j+side rev)=y →
    Strand rev B T k (T j) ys → Strand rev B T k j (y::ys)

variable {B T H : Labels} {A : Adj}

theorem Strand.bound (s : Strand rev B T k i xs) : i ≤ k := by
  cases s with
  | nil => omega
  | cons _ h _ _ => exact h

theorem Strand.grow (s : Strand rev B T k i xs) (v : ℕ) :
    Strand rev B (modifyAt T (k+1) v) (k+1) i xs := by
  induction s with
  | nil => exact .nil
  | @cons j y ys pos h r _ ih =>
    refine .cons pos (by omega) r ?_
    rw [modifyAt,ite_eq_right (by omega : ¬ k+1=j)]
    exact ih

def Links (rev : Bool) (B T H : Labels) (k : ℕ) (A : Adj) :=
  ∀ a, Strand rev B T k (H a) (A a)

theorem Links.extend (s : Links rev B T H k A) (v : B (2*(k+1)+side rev)=y) (x : ℕ) :
    Links rev B (modifyAt T (k+1) (H x)) (modifyAt H x (k+1)) (k+1)
      (modifyAt A x (y::A x)) := by
  intro z
  by_cases h : x=z
  · subst z
    simp only [modifyAt,ite_true]
    refine .cons (by omega) le_rfl v ?_
    rw [show modifyAt T (k+1) (H x) (k+1) = H x from ite_eq_left rfl]
    exact (s x).grow _
  simp only [modifyAt,ite_eq_right h]
  exact (s z).grow _

theorem Strand.opened (s : Strand rev B T k i (y::ys)) :
    0<i ∧ i≤k ∧ B (2*i+side rev)=y ∧ Strand rev B T k (T i) ys := by
  cases s with
  | cons p l v t => exact ⟨p,l,v,t⟩

theorem Strand.endEq (s : Strand rev B T k i []) : i=0 := by cases s;rfl

theorem Links.drop (s : Links rev B T H k A) (ha : A x=y::ys) :
    0 < H x ∧ H x ≤ k ∧ B (2*H x+side rev)=y ∧ T (H x) ≤ k ∧
    Links rev B T (modifyAt H x (T (H x))) k (modifyAt A x ys) := by
  have h := s x
  rw [ha] at h
  obtain ⟨pos,le,v,tail⟩ := h.opened
  ·
    refine ⟨pos,le,v,tail.bound,fun z => ?_⟩
    unfold modifyAt;split
    · rename_i e;subst z;exact tail
    exact s z

def Pool (V : List ℕ) (G : Net) (k : ℕ) (A : Adj) :=
  (∀ x y, y ∈ A x ↔ G x y) ∧ bill V A=k

def extendGraph (G : Net) (x y : ℕ) : Net := fun i j => G i j ∨ (i=x ∧ j=y)

theorem Pool.extend (s : Pool V G k A) (hx : x∈V) (y : ℕ) :
    Pool V (extendGraph G x y) (k+1) (modifyAt A x (y::A x)) := by
  constructor
  · intro i j
    by_cases e : x=i
    · subst i;simp [extendGraph,modifyAt,s.1,or_comm]
    simp [extendGraph,modifyAt,s.1,e,Ne.symm e]
  have h := bill_set (a:=A) hx (y::A x)
  rw [s.2,List.length_cons] at h;omega

def Valid (n : ℕ) (es : List Edge) := ∀ e∈es, e.1<n ∧ e.2<n

theorem end_mem (h : (x,y) ∈ es) : x∈flatList es ∧ y∈flatList es :=
  ⟨List.mem_flatMap.mpr ⟨(x,y),h,by simp⟩,List.mem_flatMap.mpr ⟨(x,y),h,by simp⟩⟩

theorem Valid.bound (ok : Valid n es) (m : x∈flatList es) : x<n := by
  obtain ⟨⟨i,j⟩,h,g⟩ := List.mem_flatMap.mp m
  have u := ok _ h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl
  · exact u.1
  exact u.2

end ShortcutRAM.Components
