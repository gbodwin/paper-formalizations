import Spanning.CenterWork
import Spanning.LevelBudget

namespace Spanning.Scan
open Color Multi Finset
variable {n : ℕ}

theorem at_neighbor (I : Input n) (x v : Vertex n) :
    v ∈ I.neighbors x ↔ Link I.graph v x := by
  rw [I.exactList]
  constructor
  · intro h
    rcases le_total x v with a|a
    · exact Or.inr (by simpa [key,min_eq_left a,max_eq_right a] using h)
    · exact Or.inl (by simpa [key,min_eq_right a,max_eq_left a] using h)
  · rintro (h|h)
    · rw [key_swap,canonical I.simple h]
      exact h
    · rw [canonical I.simple h]
      exact h

theorem rows_match (I : Input n) (v : Vertex n) :
    nb I.graph v = (I.neighbors v).toFinset := by
  ext w
  rw [nb,mem_filter,List.mem_toFinset,at_neighbor]
  simp only [mem_univ,true_and,Link,or_comm]

theorem degree_match (I : Input n) (v : Vertex n) : deg I.graph v = I.degree v := by
  change (nb I.graph v).card = _
  rw [rows_match,List.toFinset_card_of_nodup (I.unique v)]
  rfl

theorem average_input (I : Input n) : volume I.graph = 2*I.graph.card := by
  simp only [volume,degree_match,Levels.handshake]

abbrev Names (n : ℕ) := Vertex n → Option (Vertex n)

def paint (x : Vertex n) (a : Names n) : List (Vertex n) → Names n
| [] => a
| v::vs => Function.update (paint x a vs) v (some x)

theorem paint_at (x v : Vertex n) (a : Names n) (vs : List (Vertex n)) :
    paint x a vs v = if v ∈ vs then some x else a v := by
  induction vs with
  | nil => simp [paint]
  | cons t ts ih =>
    by_cases eq : v = t
    · subst t; simp [paint]
    · simp only [paint,Function.update_of_ne eq,List.mem_cons,eq,false_or,ih]

/-- Arrange centers in the reverse of the reference order, with
unconditional overwrites. The first adjacent center wins. -/
def paintAll (I : Input n) (F : Finset ℕ) (w : Vertex n → ℕ) :
    List (Vertex n) → Names n × ℕ
| [] => (fun _ => none,0)
| x::xs =>
  let t := paintAll I F w xs
  if w x ∉ F then (paint x t.1 (I.neighbors x), t.2 + I.degree x) else t

theorem painted (I : Input n) (F : Finset ℕ) (w : Vertex n → ℕ) (v : Vertex n)
    (xs : List (Vertex n)) :
    (paintAll I F w xs).1 v = pick I.graph F w v xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : w x ∉ F
    · simp [paintAll,h,paint_at,at_neighbor,ih,pick]
    · simp only [paintAll,h,ite_false,pick,false_and,ih]

end Spanning.Scan
