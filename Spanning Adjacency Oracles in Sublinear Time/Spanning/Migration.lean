import Spanning.Members

namespace Spanning.Sampling
open Finset State
variable {V : Type} [DecidableEq V] [Fintype V]

def overwrite (labels : V → V) (dest : V) : List V → (V → V) × ℕ
| [] => (labels,0)
| x::xs =>
  let z := overwrite labels dest xs
  (fun y => if y=x then dest else z.1 y,z.2+1)

omit [Fintype V] in
theorem overwrite_eq (labels : V → V) (dest : V) (xs : List V) :
    overwrite labels dest xs = (fun y => if y ∈ xs then dest else labels y,xs.length) := by
  induction xs with
  | nil => simp [overwrite]
  | cons x xs ih =>
    rw [overwrite,ih]
    simp only [List.length_cons,Prod.mk.injEq,and_true]
    funext y
    by_cases h : y=x <;> simp [h]

variable {s : State V} {a : V → Row V} {b : ℕ} {e : V × V} {G : Graph V}

def sourceId (s : State V) (b : ℕ) (e : V × V) := if s.active b e.1 then e.1 else e.2
def targetId (s : State V) (b : ℕ) (e : V × V) := if s.active b e.1 then e.2 else e.1

def migration (s : State V) (a : V → Row V) (b : ℕ) (e : V × V) :=
  let u := sourceId s b e
  let v := targetId s b e
  let xs := (a (s.label u)).members
  let z := overwrite s.label (s.label v) xs
  let r := prepend xs (a (s.label v))
  let table := fun i => if i=s.label v then r.1 else a i
  (State.mk (insert e s.saved) z.1,table,z.2+r.2)

theorem Named.migrate (ok : Named s a) (he : e ∈ successes G s b) :
    let z := migration s a b e
    z.1 = physical s b e ∧ Named z.1 z.2.1 ∧ z.2.2 ≤ 2*(leaving s b e).card := by
  let u := sourceId s b e
  let v := targetId s b e
  have ne : s.label u ≠ s.label v := by
    have h := (mem_filter.mp he).2.1
    unfold u v sourceId targetId
    split <;> simp [h,h.symm]
  have idents : physical s b e = redirect s e u v := by
    unfold u v sourceId targetId physical redirect shifted renameTo
    split <;> simp [mem_block]
  have labels : (migration s a b e).1 = redirect s e u v := by
    simp only [migration,overwrite_eq,redirect,u,v]
    congr 1
    funext y
    have eq := (ok (sourceId s b e)).2.1
    have mem : y ∈ (a (s.label (sourceId s b e))).members ↔
        s.label y = s.label (sourceId s b e) := by
      rw [← List.mem_toFinset,eq,mem_block]
    simp [mem]
  have rows : (migration s a b e).2.1 = newRows s a u v := by
    funext i
    simp only [migration,newRows,u,v]
    by_cases h : i=s.label (targetId s b e) <;> simp [h]
  have moved : s.block u = shifted s b e := by
    unfold u sourceId shifted
    split <;> rfl
  refine ⟨labels.trans idents.symm,?_,?_⟩
  · rw [labels,rows]
    exact ok.rebuild ne _
  · have n := card_le_card (transfer he)
    rw [← moved] at n
    have len : (a (s.label u)).members.length ≤ (leaving s b e).card := by
      rw [← (ok u).2.2,ok.size]
      exact n
    simp only [migration,overwrite_eq,prepend_spec]
    unfold u at len
    omega

end Spanning.Sampling
