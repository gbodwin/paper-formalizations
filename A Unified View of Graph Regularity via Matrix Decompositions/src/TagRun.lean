import TagScan
import BitPart
namespace GraphRegularity.Occ.Stack.Tag

def grid (xs ys : List (List Bool)) := xs.map fun x => agree x ys

theorem loop (o : Tape) (w : ℕ) (xs ys : List (List Bool))
    (hx : ∀ x ∈ xs, x.length = w) (hy : ∀ y ∈ ys, y.length = w) :
    move^[xs.length * cost ys.length w] ⟨.next,tape xs,tape ys,[],[],o⟩ =
      ⟨.next,[],tape ys,[],[],(tape (grid xs ys)).reverse ++ o⟩ := by
  induction xs generalizing o with
  | nil => simp [grid,tape]
  | cons x xs ih =>
    have t : tape (x::xs) = row x ++ tape xs := by simp [tape]
    have e := nextRun (tape xs) o x ys (fun y h => (hy y h).trans (hx x (by simp)).symm)
    rw [hx x (by simp)] at e
    rw [t,List.length_cons,Nat.succ_mul,Function.iterate_add_apply,e,
      ih _ (fun z h => hx z (by simp [h]))]
    simp [tape,grid]

def total (n w : ℕ) := n*(w+1)+n*cost n w+n*(n+1)+3

theorem execute (w : ℕ) (xs : List (List Bool)) (h : ∀ x ∈ xs, x.length = w) :
    move^[total xs.length w] (beginOn (tape xs).reverse) =
      ⟨.stop,[],tape xs,tape (grid xs xs),[],[]⟩ := by
  have h₁ := tape_len w xs h
  have h₂ : (tape (grid xs xs)).length = xs.length*(xs.length+1) := by
    rw [tape_len xs.length _ (by simp [grid,agree])]
    simp [grid]
  have e : total xs.length w =
    1+((tape (grid xs xs)).reverse.length+(1+(xs.length * cost xs.length w+
      (1+(tape xs).reverse.length)))) := by
    rw [List.length_reverse,List.length_reverse,h₁,h₂]; unfold total; omega
  rw [e,beginOn,Function.iterate_add_apply,Function.iterate_add_apply,Function.iterate_add_apply,
    Function.iterate_add_apply,Function.iterate_add_apply,copyRun,List.reverse_reverse,
    List.append_nil,Function.iterate_one,move,loop _ _ _ _ h h,move,List.append_nil,flushRun,move]
  simp

variable {n : ℕ}
def encode (f : Fin n → List Bool) := (List.finRange n).map f
def matching (f : Fin n → List Bool) := fun p : Fin n × Fin n => decide (f p.1 = f p.2)

theorem matrix (f : Fin n → List Bool) (w : ℕ) (h : ∀ i, (f i).length = w) :
    move^[total n w] (beginOn (tape (encode f)).reverse) =
      ⟨.stop,[],tape (encode f),tape (inputRows (matching f)),[],[]⟩ := by
  have a := execute w (encode f) (by simp [encode,h])
  rw [show (encode f).length = n by simp [encode]] at a
  have z : grid (encode f) (encode f) = inputRows (matching f) := by
    unfold grid encode inputRows
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    simp [agree,bits,matching,Function.comp_def]
  rw [z] at a
  exact a

end GraphRegularity.Occ.Stack.Tag
