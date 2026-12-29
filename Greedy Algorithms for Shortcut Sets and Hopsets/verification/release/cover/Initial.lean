import ListsBuilt
namespace ShortcutRAM.Components
variable {G : Net} {V : List ℕ} {f : Labels} {p q : Book} {x y z i j : ℕ} {xs ys : List ℕ}
variable {c : Config} {m t : Mem} {es ds : List Edge} {n k a b l : ℕ} {rev : Bool}
open Cmd E
variable {M : Pic} {u : State} {h k' : ℕ}

theorem grouped {B : Labels}
    (h : ∀ j (hj : j<es.length), B (k+2*j)=es[j].1 ∧ B (k+2*j+1)=es[j].2) :
    Span B k (flatList es) := by
  induction es generalizing k with
  | nil => intro i hi;simp at hi
  | cons e s ih =>
    have first := h 0 (by simp)
    simp only [Nat.mul_zero,Nat.add_zero,List.getElem_cons_zero] at first
    have rest : Span B (k+2) (flatList s) := by
      apply ih
      intro j hj
      have g := h (j+1) (by simpa)
      rw [show k+2*(j+1)=k+2+2*j by omega,List.getElem_cons_succ] at g
      exact g
    change Span B k (e.1::e.2::flatList s)
    intro i hi
    match i with
    | 0 => exact first.1
    | 1 => exact first.2
    | j+2 =>
      rw [show k+(j+2)=k+2+j by omega]
      exact rest j (by simp only [List.length_cons] at hi;omega)

theorem untouched (n l : ℕ) (es : List Edge) (ne : 1%256≠b%256) :
    rd (loadInput n l es.toArray).1 b = fun _ => 0 := by
  funext j
  have no (c : Config) (k : ℕ) : rd (readPairs c k).1 b j = 0 := by
    induction k with
    | zero => simp [readPairs,rd]
    | succ k ih => rw [readPairs];dsimp only;rw [read_other ne,read_other ne,ih]
  simp only [loadInput,read_other ne,no]

theorem blank_ready (z : ∀ b : ℕ, 1%256≠b%256 → rd m b=(fun _ => 0))
    (inp : Source n l es (rd m 1)) : Ready n l es [] (pic m) := by
  have empty : Blank (pic m) := by
    exact ⟨congrFun (z 0 (by decide)) 2,congrFun (z 0 (by decide)) 3,congrFun (z 0 (by decide)) 4,congrFun (z 0 (by decide)) 8,z 7 (by decide),z 10 (by decide),z 11 (by decide),z 12 (by decide)⟩
  refine ⟨inp,empty,?_,?_⟩
  · refine ⟨fun _ => [],?_,by simp [Pool,bill,Raw]⟩
    intro x
    change Strand false _ _ _ (rd m 4 x) []
    rw [z 4 (by decide)];exact .nil
  refine ⟨fun _ => [],?_,by simp [Pool,bill,Raw,flipNet]⟩
  intro x
  change Strand true _ _ _ (rd m 6 x) []
  rw [z 6 (by decide)];exact .nil


theorem raw_ready (ok : Valid n es) (hl : l≤n) :
    Ready n l es [] (pic (loadInput n l es.toArray).1) := by
  let m := (loadInput n l es.toArray).1
  have z (b : ℕ) (ne : 1%256≠b%256) : rd m b=(fun _ => 0) := untouched _ _ _ ne
  have inp : Source n l es (rd m 1) := by
    obtain ⟨a,b,h⟩ := header n l es.toArray hl
    rw [List.size_toArray] at h
    refine ⟨a,b,h,grouped ?_⟩
    intro j hj
    have t := endpoints n l es.toArray (by simpa [Valid] using ok) j (by simpa)
    simpa [m,List.getElem?_eq_getElem hj,show 4+2*j=3+2*j+1 by omega] using t
  exact blank_ready z inp
end ShortcutRAM.Components
