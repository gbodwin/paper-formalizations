import KeyNode
namespace GraphRegularity.Gate.Blocks
open Addr Machine
variable {n k : ℕ}
def order (k : ℕ) := (List.finRange k) ×ˢ (List.finRange k)
theorem index (x : Fin k × Fin k) : At (order k) (finProdFinEquiv x).val x := by
  obtain ⟨i,j⟩ := x
  have u : At (List.finRange k) i.val i := by simp [At]
  have a := At.flat (fun v => (List.finRange k).map (Prod.mk v)) u
    (n := k) (by simp) (atRange (Prod.mk i) j)
  rw [show (finProdFinEquiv (i,j)).val = i.val*k+j.val from
    show j.val+k*i.val = i.val*k+j.val by ring]
  exact a
theorem order_eq (k : ℕ) : order k = Occ.Stack.pairsList k := by
  apply List.ext_getElem
  · simp [order,Occ.Stack.pairsList,List.length_product]
  intro i hi hj
  have h : i < k*k := by simpa [order,List.length_product] using hi
  have t := index (finProdFinEquiv.symm (⟨i,h⟩ : Fin (k*k)))
  rw [Equiv.apply_symm_apply,At] at t
  rw [List.getElem?_eq_getElem hi] at t
  simpa [Occ.Stack.pairsList] using Option.some.inj t

def group (P : Occ.Part (Fin n)) (i : Fin P.k) : Tape :=
  (List.finRange n).map fun v => decide (P.f v = i)
def pair (P : Occ.Part (Fin n)) (x : Fin P.k × Fin P.k) : Cut (Fin n) :=
  (fun v => decide (P.f v = x.1),fun v => decide (P.f v = x.2))
def requests (P : Occ.Part (Fin n)) :=
  (Occ.Stack.pairsList P.k).flatMap fun x => reply (pair P x)
theorem reply_eq (P : Occ.Part (Fin n)) (x : Fin P.k × Fin P.k) :
    reply (pair P x) = Gate.row (group P x.1) ++ Gate.row (group P x.2) := by
  simp [reply,pair,Occ.Stack.Tr.packed,Occ.Stack.weakFields,Occ.Stack.tape,
    Occ.Stack.row,Gate.row,group]
def rows (l : List Tape) := l.flatMap Gate.row
def both (l : List Tape) (x : Tape) := l.flatMap fun y => Gate.row x ++ Gate.row y
def all (l : List Tape) := l.flatMap (both l)
theorem ordered (P : Occ.Part (Fin n)) :
    all (Occ.Stack.code P) = requests P := by
  rw [requests,← order_eq]
  change _ = List.flatMap _ ((List.finRange P.k).flatMap fun i => (List.finRange P.k).map (Prod.mk i))
  rw [List.flatMap_assoc]
  simp only [all,Occ.Stack.code,List.flatMap_map,both,reply_eq,group]
end GraphRegularity.Gate.Blocks
