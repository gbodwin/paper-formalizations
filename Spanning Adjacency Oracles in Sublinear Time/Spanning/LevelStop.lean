import Spanning.Levels

namespace Spanning.Levels
variable {n : ℕ} {I : Input n} (p : Schedule I)

theorem last_empty (v : Vertex n) : start p p.rounds v = none := by
  obtain ⟨m,e⟩ := Nat.exists_eq_succ_of_ne_zero p.positive.ne'
  rw [e]
  cases q : start p (m+1) v with
  | none => rfl
  | some c =>
    have u := (parent p q).1
    simp [chosen,e] at u

theorem terminates (v : Vertex n) : ∃ t, start p (t+1) v = none :=
  ⟨p.rounds-1,by rw [Nat.sub_add_cancel p.positive,last_empty]⟩

def stop (v : Vertex n) := Nat.find (terminates p v)

theorem after_stop (v : Vertex n) : start p (stop p v+1) v = none :=
  Nat.find_spec (terminates p v)

theorem stop_lt (v : Vertex n) : stop p v < p.rounds := by
  have h : stop p v ≤ p.rounds-1 := Nat.find_min' (terminates p v) (by
    rw [Nat.sub_add_cancel p.positive,last_empty])
  have a := p.positive
  omega

theorem active {t : ℕ} {v : Vertex n} (h : t ≤ stop p v) :
    start p t v ≠ none := by
  cases t with
  | zero => simp [start]
  | succ t => exact Nat.find_min (terminates p v) h

theorem gone {t : ℕ} {v : Vertex n} (h : stop p v < t) :
    start p t v = none := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases e : t = stop p v
    · rw [e,after_stop]
    exact inactive p (ih (by omega))

theorem stage_iff {t : ℕ} {v : Vertex n} :
    (∃ c, start p t v = some c) ↔ t ≤ stop p v := by
  constructor
  · rintro ⟨c,e⟩
    by_contra! no
    rw [gone p no] at e
    contradiction
  · intro h
    have q := active p h
    cases e : start p t v with
    | none => contradiction
    | some x => exact ⟨x,rfl⟩

theorem finalized_iff {t : ℕ} {v : Vertex n} :
    stop p v = t ↔ start p t v ≠ none ∧ start p (t+1) v = none := by
  constructor
  · intro e
    subst t
    exact ⟨active p le_rfl,after_stop p v⟩
  · rintro ⟨a,b⟩
    have u : ¬stop p v < t := fun h => a (gone p h)
    have w : ¬t+1 ≤ stop p v := fun h => active p h b
    omega

end Spanning.Levels
