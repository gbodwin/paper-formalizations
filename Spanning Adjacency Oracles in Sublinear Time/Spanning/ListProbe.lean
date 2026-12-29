import Spanning.ListBoard

namespace Spanning.Explicit
open Finset
variable {r p : ℕ} {A : Type}

noncomputable def mark : Probe (4*r) → Option (Tile r)
| .degree _ => none
| .entry x j => if h : j < r then some (slot (lab r x) ⟨j,h⟩) else none
| .matrix x y => some (slot (lab r x) (lab r y).2.2)

theorem unseen (t : Tile r) (q : Probe (4*r)) (h : mark q ≠ some t) :
    (board (some t)).reply q = (board (r := r) none).reply q := by
  cases q with
  | degree => simp only [Input.reply,degree]
  | entry x j =>
    by_cases a : j < r
    · have e : t ≠ slot (lab r x) ⟨j,a⟩ := fun b => h (by simp [mark,a,b])
      simp [Input.reply,Input.entry,board,row,a,next,e]
    · simp [Input.reply,Input.entry,board,row,a]
  | matrix x y =>
    have e : t ≠ slot (lab r x) (lab r y).2.2 := fun b => h (by simp [mark,b])
    have a : key x y ∈ (board (some t)).graph ↔
        key x y ∈ (board (r := r) none).graph := by
      rw [← Input.exactList,← Input.exactList]
      change y ∈ row (some t) x ↔ y ∈ row none x
      rw [member,member]
      simp [next,e]
    simp only [Input.reply,Input.adj,a]

noncomputable def seen : {p : ℕ} → Tree (4*r) A p → Finset (Tile r)
| _, .done _ => ∅
| _, .call q k => (mark q).toFinset ∪ seen (k ((board none).reply q))

theorem few (T : Tree (4*r) A p) : (seen T).card ≤ p := by
  induction T with
  | done => simp [seen]
  | call q k ih =>
    rw [seen]
    have c : (mark q).toFinset.card ≤ 1 := by cases mark q <;> simp
    exact (card_union_le ..).trans ((Nat.add_le_add c (ih _)).trans_eq (Nat.add_comm ..))

theorem frozen (T : Tree (4*r) A p) (t : Tile r) (h : t ∉ seen T) :
    T.run (board (some t)) = T.run (board none) := by
  induction T with
  | done => rfl
  | call q k ih =>
    rw [seen,mem_union,not_or] at h
    have e : mark q ≠ some t := by
      intro b
      exact h.1 (by simp [b])
    simp only [Tree.run,unseen t q e,ih _ h.2]

end Spanning.Explicit
