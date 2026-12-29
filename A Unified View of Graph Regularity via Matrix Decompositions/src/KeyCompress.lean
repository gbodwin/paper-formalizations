import KeyCycle
namespace GraphRegularity.Gate.Key
open Machine TableRun
variable {n r b D : ℕ} {w : DistQ n} (C : Fin r → Cut (Fin n)) (U : Finset (Fin n))
def keep (w : DistQ n) (D : ℕ) (L : List (Finset (Fin n))) :=
  (compress (compareKeys w C D U) L).1
theorem lengthKeep (w : DistQ n) (D : ℕ) (L : List (Finset (Fin n))) :
    (keep C U w D L).length ≤ L.length := by
  induction L with
  | nil => exact le_rfl
  | cons X L ih =>
    unfold keep at *
    rw [compress,List.length_cons]
    dsimp only
    split
    · exact ih.trans (Nat.le_succ _)
    · exact Nat.succ_le_succ ih

theorem rowMono (n r b : ℕ) {i j : ℕ} (h : i ≤ j) :
    rowTime n r b i ≤ rowTime n r b j := by unfold rowTime checks; gcongr
theorem many [NeZero n] (h : Input b D w) (L : List (Finset (Fin n)))
    (hl : ∀ X ∈ L, X ⊆ U) (l : Rows) (m : ℕ) (hm : L.length ≤ m) :
    Within tick (L.length*rowTime n r b m)
      (atRow C U b w D (Pool.input (vs n) L ++ l) [])
      (atRow C U b w D l (keep C U w D L)) := by
  induction L generalizing l with
  | nil => rw [List.length_nil,zero_mul]; exact .exactT (.refl _)
  | cons X L ih =>
    have z := hl X (by simp)
    have q := fun Y (p : Y ∈ L) => hl Y (List.mem_cons_of_mem _ p)
    rw [List.length_cons] at hm
    have p := ih q (row (mask (vs n) X).reverse ++ l) (by omega)
    have sub : ∀ Y ∈ keep C U w D L, Y ⊆ U :=
      fun Y e => q Y ((local_keys w C D U L).1 e)
    have g := (round C U h X z l _ sub).mono (rowMono n r b
      ((lengthKeep C U w D L).trans (show L.length ≤ m by omega)))
    rw [List.length_cons,Nat.succ_mul,Pool.inputCons,List.append_assoc]
    rw [keep,compress]
    exact p.trans g

def total (n r b j : ℕ) := j*rowTime n r b j + (j*(size n r b+1)+1+1)
def start (b : ℕ) (w : DistQ n) (D : ℕ) (raw : Rows) :=
  State.next (bank n r) (mem b w D) (suffix C U) raw [] []
theorem compressed [NeZero n] (h : Input b D w) (L : List (Finset (Fin n)))
    (hl : ∀ X ∈ L, X ⊆ U) :
    Within tick (total n r b L.length)
      (start C U b w D (Pool.input (vs n) L))
      (.done (bank n r) (mem b w D) (suffix C U) (Pool.saved (vs n) (keep C U w D L))) := by
  have g := many C U h L hl [] _ le_rfl
  rw [List.append_nil] at g
  let K := keep C U w D L
  have z := cleanT (bank n r) (mem b w D) (suffix C U) (files C b w D U K)
    (Pool.saved (vs n) K)
  rw [fileSize] at z
  have t := lengthKeep C U w D L
  exact g.trans ((Within.cons (x := atRow C U b w D [] K) (f := tick) rfl (Within.exactT z)).mono
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.mul_le_mul_right _ t))))
end GraphRegularity.Gate.Key
