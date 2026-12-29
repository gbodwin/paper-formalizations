import RoundPrepare
namespace GraphRegularity.Gate.Pool
variable {V : Type} [DecidableEq V] (l : List V)
def input (L : List (Finset V)) := L.reverse.flatMap fun S => row (mask l S).reverse
def saved (L : List (Finset V)) := L.flatMap fun S => row (mask l S)
theorem inputCons (S : Finset V) (L : List (Finset V)) :
    input l (S::L) = input l L ++ row (mask l S).reverse := by
  simp [input]

@[simp] theorem savedSize (L : List (Finset V)) :
    (saved l L).length = L.length*(l.length+1) := by
  induction L with
  | nil => simp [saved]
  | cons S L ih =>
    rw [saved,List.flatMap_cons,List.length_append,← saved,ih]
    simp [row,mask,Nat.succ_mul,add_comm]

def totalTime (n k : ℕ) := n+1 + (per n + (k*(per n+1)+1))
variable [Fintype V] (hn : l.Nodup) (hu : l.toFinset = Finset.univ)
variable (g : V → V → Bool) (m b : Bool)
include hn hu

theorem prepare (L : List (Finset V)) (s t : Rows) (d : Store) (f : Tape) (z : Bool) :
    let graph := Edges.matrix g l l
    Within (step m b) (L.length*(per l.length+1))
      (.again (input l L ++ s) t graph d f z)
      (.again s (saved l L ++ t) graph (table (width l.length) (L.map (points (graphQ g) b)) ++ d)
        (L.map (accepts (halves m l.length)) ++ f) z) := by
  intro graph
  induction L generalizing s with
  | nil =>
    rw [List.length_nil,zero_mul]
    exact .exactT (.refl _)
  | cons S L ih =>
    rw [inputCons,List.append_assoc,List.length_cons,Nat.succ_mul]
    have u := single l hn hu g m b S s (saved l L ++ t)
      (table (width l.length) (L.map (points (graphQ g) b)) ++ d)
      (L.map (accepts (halves m l.length)) ++ f) (some z)
    have a : (row (mask l S).reverse ++ s).isEmpty = false := by simp [row]
    have v : saved l (S::L) = row (mask l S) ++ saved l L := rfl
    rw [v,List.append_assoc,List.map_cons,table_cons,List.append_assoc,List.map_cons,List.cons_append]
    exact (ih (row (mask l S).reverse ++ s)).trans (.cons (by simp only [step,a]; rfl) u)

theorem ready (L : List (Finset V)) :
    let graph := Edges.matrix g l l
    let M := L ++ [∅]
    Within (step m b) (totalTime l.length L.length)
      (beginPool l.length (input l L) graph)
      (.ready (saved l M) graph (table (width l.length) (M.map (points (graphQ g) b)))
        (L.map (accepts (halves m l.length))) (halves m l.length 0)) := by
  intro graph M
  have a := seedT m b l.length (input l L) graph
  have t := single l hn hu g m b ∅ (input l L) [] [] [] none
  have empty : (mask l ∅).reverse = List.replicate l.length false := by
    have e : mark (∅ : Finset V) = fun _ => false := by funext i; simp [mark]
    simp [mask,e]
  dsimp only at t
  rw [empty,Finset.card_empty,List.append_nil,List.append_nil] at t
  have u := prepare l hn hu g m b L [] (row (mask l ∅))
    (record (width l.length) (points (graphQ g) b ∅)) [] (halves m l.length 0)
  simp only [List.append_nil] at u
  have v : saved l M = saved l L ++ row (mask l ∅) := by simp [M,saved]
  have w : table (width l.length) (M.map (points (graphQ g) b)) =
      table (width l.length) (L.map (points (graphQ g) b)) ++
      record (width l.length) (points (graphQ g) b ∅) := by simp [M,table]
  rw [v,w]
  exact (Within.exactT a).trans (t.trans (u.trans (.one rfl)))
end GraphRegularity.Gate.Pool
