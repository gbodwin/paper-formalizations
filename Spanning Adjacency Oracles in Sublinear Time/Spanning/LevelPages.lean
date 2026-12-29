import Spanning.LevelTrace

namespace Spanning.Levels
open Finset
variable {n : ℕ} {I : Input n} (p : Schedule I)

/-- Index arithmetic is charged for all rows, including inactive ones. -/
abbrev Slot (n : ℕ) := ℕ × Vertex n

def page (p : Schedule I) := (range p.rounds) ×ˢ (univ : Finset (Vertex n))

def area := ∑ z ∈ page p, (p.sample z.1 z.2).length

theorem area_eq : area p = reads p p.rounds := by
  rw [area,page,sum_product]
  rfl

theorem page_count : (page p).card = p.rounds*n := by
  simp [page,Vertex]

theorem page_ok (t : ℕ) (v : Vertex n) : (t,v) ∈ page p ↔ t < p.rounds := by
  simp [page]

def joining (t : ℕ) (a : Labels n) (v : Vertex n) : List (Edge n) :=
  if a v ≠ none ∧ live p t a v = false then (pick p t a v).toList.map (key v) else []

theorem joining_length (t : ℕ) (a : Labels n) (v : Vertex n) :
    (joining p t a v).length ≤ 1 := by
  rw [joining]
  split
  · cases pick p t a v <;> simp
  · simp

theorem joining_iff (t : ℕ) (v : Vertex n) (e : Edge n) :
    e ∈ joining p t (start p t) v ↔ ∃ w, e = key v w ∧ joins p t v w := by
  rw [joining]
  split
  · rename_i h
    simp [joins,h.1,h.2,eq_comm,and_comm]
  · rename_i h
    simp only [List.not_mem_nil,false_iff,not_exists]
    exact fun w wt => h ⟨wt.2.1,wt.2.2.1⟩

noncomputable def joinsAll (h : Trace n) :=
  (page p).toList.flatMap fun z => joining p z.1 (h.rows z.1) z.2

theorem joins_all (e : Edge n) :
    e ∈ joinsAll p (trace p p.rounds).val ↔
      ∃ v w, e = key v w ∧ ∃ t < p.rounds, joins p t v w := by
  rw [joinsAll,List.mem_flatMap]
  constructor
  · rintro ⟨⟨t,v⟩,ht,h⟩
    have le := (page_ok p t v).mp (mem_toList.mp ht)
    rw [trace_rows p _ _ le.le,joining_iff] at h
    obtain ⟨w,eq,j⟩ := h
    exact ⟨v,w,eq,t,le,j⟩
  · rintro ⟨v,w,eq,t,le,j⟩
    refine ⟨(t,v),mem_toList.mpr ((page_ok p t v).mpr le),?_⟩
    rw [trace_rows p _ _ le.le,joining_iff]
    exact ⟨w,eq,j⟩

end Spanning.Levels
