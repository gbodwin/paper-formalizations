import Payload
namespace ShortcutRAM.Components
variable {G : Net} {V : List ℕ} {f : Labels} {p q : Book} {x y z i j : ℕ} {xs ys : List ℕ}
variable {c : Config} {m t : Mem} {es ds : List Edge} {n k a b l : ℕ} {rev : Bool}
open Cmd E
variable {M : Pic} {u : State} {h k' : ℕ}

def flatList (es : List Edge) := es.flatMap (fun e => [e.1,e.2])
@[simp] theorem flat_length (es : List Edge) : (flatList es).length = 2*es.length := by
  induction es with
  | nil => rfl
  | cons e t ih =>
    change (e.1::e.2::flatList t).length = _
    simp;omega

def Span (B : Labels) (k : ℕ) (xs : List ℕ) :=
  ∀ i (hi : i<xs.length), B (k+i)=xs[i]

theorem Span.split {B : Labels} (h : Span B k (x::xs)) :
    B k=x ∧ Span B (k+1) xs := by
  refine ⟨h 0 (by simp),?_⟩
  intro i hi
  rw [show k+1+i=k+(i+1) by omega];exact h (i+1) (by simp [hi])

theorem Span.right {B : Labels} (h : Span B k (xs++ys)) : Span B (k+xs.length) ys := by
  intro i hi
  have e := h (xs.length+i) (by simp [hi])
  simpa [List.getElem_append_right,Nat.add_assoc] using e

theorem Span.snoc {B : Labels} (h : Span B k xs) :
    Span (modifyAt B (k+xs.length) x) k (xs++[x]) := by
  intro i hi
  by_cases l : i<xs.length
  · rw [List.getElem_append_left l,modifyAt,ite_eq_right (by omega)];exact h _ _
  simp only [List.length_append,List.length_cons,List.length_nil] at hi
  have eq : i=xs.length := by omega
  subst i;simp [modifyAt]

def Wrote (M : Pic) (es : List Edge) := M.r8=es.length ∧ Span M.b13 3 (flatList es)

theorem Wrote.emit (h : Wrote M es) : Wrote (M.emit a b) (es++[(a,b)]) := by
  refine ⟨by simp [Pic.emit,h.1],?_⟩
  have p := (h.2.snoc (x:=a)).snoc (x:=b)
  simp only [List.length_append,List.length_cons,List.length_nil,flat_length,←h.1,
    show 3+(2*M.r8+(0+1))=4+2*M.r8 by omega,List.append_assoc] at p
  rw [show flatList (es++[(a,b)])=flatList es++[a,b] by simp [flatList]]
  exact p

/-- Stack grows by increasing address. -/
def Stack (B : Labels) (xs : List ℕ) := Span B 1 xs.reverse

theorem Stack.snoc {B : Labels} (h : Stack B xs) :
    Stack (modifyAt B (xs.length+1) x) (x::xs) := by
  have e := Span.snoc (x:=x) h
  simpa [Stack,List.reverse_cons,add_comm 1] using e

theorem Stack.view {B : Labels} (h : Stack B (x::xs)) :
    B (xs.length+1)=x ∧ Stack B xs := by
  unfold Stack at *
  rw [List.reverse_cons] at h
  refine ⟨?_,fun i hi => ?_⟩
  · have e := h xs.length (by simp)
    rw [List.getElem_append_right (by simp)] at e
    simpa [add_comm] using e
  have e := h i (by simp only [List.length_append];omega)
  rwa [List.getElem_append_left hi] at e

def Source (n ell : ℕ) (es : List Edge) (B : Labels) :=
  B 0=n ∧ B 1=ell ∧ B 2=es.length ∧ Span B 3 (flatList es)

theorem Source.read {es' : List Edge} {B : Labels} (src : Source n l es B)
    (eq : es=ds++(x,y)::es') : B (2*(ds.length+1)+1)=x ∧ B (2*(ds.length+1)+2)=y := by
  have h := src.2.2.2
  rw [eq,show flatList (ds++(x,y)::es')=flatList ds++x::y::flatList es' by simp [flatList]] at h
  obtain ⟨a,b⟩ := h.right.split
  have t := b.split.1
  rw [flat_length] at a t
  rw [show 2*(ds.length+1)+1=3+2*ds.length by omega,
      show 2*(ds.length+1)+2=3+2*ds.length+1 by omega,a,t];simp

end ShortcutRAM.Components
