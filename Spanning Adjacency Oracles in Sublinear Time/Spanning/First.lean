import Spanning.Execution

namespace Spanning.Sampling.Machine
open Finset State
variable {n m : ℕ}

def inspect (ok : Fin m → Bool) : ℕ → Option (Fin m)
| 0 => none
| k+1 =>
  match inspect ok k with
  | some i => some i
  | none => if h : k < m then (if ok ⟨k,h⟩ then some ⟨k,h⟩ else none) else none

def FirstSpec (ok : Fin m → Bool) (k : ℕ) : Option (Fin m) → Prop
| none => ∀ i : Fin m, i.val < k → ok i ≠ true
| some i => i.val < k ∧ ok i = true ∧ ∀ j : Fin m, j.val < k → ok j = true → i ≤ j

theorem inspect_spec (ok : Fin m → Bool) (k : ℕ) (len : k ≤ m) :
    FirstSpec ok k (inspect ok k) := by
  induction k with
  | zero => simp [inspect,FirstSpec]
  | succ k ih =>
    have a := ih (by omega)
    rw [inspect]
    cases eq : inspect ok k with
    | some i =>
      rw [eq,FirstSpec] at a
      obtain ⟨lt,yes,minimal⟩ := a
      refine ⟨by omega,yes,?_⟩
      intro j earlier good
      by_cases small : j.val < k
      · exact minimal j small good
      · omega
    | none =>
      rw [eq,FirstSpec] at a
      have h : k < m := len
      simp only [dite_eq_left h]
      split
      · rename_i yes
        refine ⟨Nat.lt_succ_self _,yes,?_⟩
        intro j _ good
        exact le_of_not_gt fun lt => a j lt good
      · rename_i no
        intro j lt good
        by_cases sm : j.val < k
        · exact a j sm good
        · have eq' : j = ⟨k,h⟩ := Fin.ext (by simp; omega)
          exact no (eq' ▸ good)

def scanTape (a : Machine n) (b : ℕ) (w : Fin m → Edge n) :=
  (inspect (fun i => useful a.store.table a.store.names b (w i)) m).map w

theorem scanTape_eq {I : Input n} (a : Machine n) (b : ℕ) (w : Fin m → Edge n)
    (legal : ∀ i, w i ∈ I.graph) :
    scanTape a b w = first (tests I a b) w := by
  let ok := fun i => useful a.store.table a.store.names b (w i)
  let ids := univ.filter (fun i => w i ∈ tests I a b)
  have mem : ∀ i, i ∈ ids ↔ ok i = true := by
    intro i
    simp [ids,tests,legal,ok]
  have spec := inspect_spec ok m le_rfl
  change (inspect ok m).map w = if h : ids.Nonempty then some (w (ids.min' h)) else none
  cases eq : inspect ok m with
  | none =>
    rw [eq,FirstSpec] at spec
    have empty : ¬ids.Nonempty := fun ⟨i,hi⟩ => spec i i.isLt ((mem i).mp hi)
    simp [empty]
  | some i =>
    rw [eq,FirstSpec] at spec
    have mi := (mem i).mpr spec.2.1
    have h : ids.Nonempty := ⟨i,mi⟩
    have q : i = ids.min' h := le_antisymm
      (spec.2.2 _ (ids.min' h).isLt ((mem _).mp (min'_mem _ h))) (min'_le _ _ mi)
    simp [h,q]

end Spanning.Sampling.Machine
