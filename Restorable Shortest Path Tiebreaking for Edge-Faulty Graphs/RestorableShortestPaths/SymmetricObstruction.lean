import Std

/-! Appendix A of Bodwin–Parter (v4). A walk on the undirected cycle C₄
is encoded by its starting vertex and its word of clockwise/counterclockwise
steps. Every Boolean word denotes a walk, including non-simple walks. -/
namespace RestorableShortestPaths.CycleFour

abbrev Vertex := Fin 4
abbrev Route := List Bool

def step (s : Vertex) (direction : Bool) : Vertex :=
  if direction then (s + 1) else (s + 3)

def finish (s : Vertex) (p : Route) : Vertex := p.foldl step s

def reverse (p : Route) : Route := p.reverse.map (!·)

def avoids (a b : Vertex) : Vertex → Route → Bool
  | _, [] => true
  | s, d :: p =>
    let t := step s d
    !((s == a && t == b) || (s == b && t == a)) && avoids a b t p

def Shortest (s t : Vertex) (p : Route) : Prop :=
  finish s p = t ∧ ∀ q, finish s q = t → p.length ≤ q.length

abbrev Choices := Vertex → Vertex → Route

def Symmetric (π : Choices) : Prop := ∀ s t, π t s = reverse (π s t)

def Restorable (π : Choices) : Prop :=
  ∀ a b s t, (b = step a true ∨ b = step a false) →
    (∃ p, finish s p = t ∧ avoids a b s p = true) →
    ∃ x, let p := π s x ++ reverse (π t x)
         finish s p = t ∧ avoids a b s p = true ∧
           ∀ q, finish s q = t → avoids a b s q = true → p.length ≤ q.length

private def canonical (s t : Vertex) (d : Bool) : Route :=
  if s = t then [] else if step s true = t then [true]
  else if step s false = t then [false] else [d,d]

private def candidates : List Route :=
  [[],[false],[true],[false,false],[false,true],[true,false],[true,true]]

private theorem short_mem {p : Route} (h : p.length ≤ 2) : p ∈ candidates := by
  cases p with
  | nil => decide
  | cons a tail =>
    cases tail with
    | nil => cases a <;> decide
    | cons b tail =>
      cases tail with
      | nil => cases a <;> cases b <;> decide
      | cons c tail => simp at h

private theorem canonical_spec (s t : Vertex) :
    finish s (canonical s t true) = t ∧ (canonical s t true).length ≤ 2 :=
  (by decide : ∀ s t, finish s (canonical s t true) = t ∧
    (canonical s t true).length ≤ 2) s t

private theorem shortest_eq (s t : Vertex) (p : Route) (h : Shortest s t p) :
    p = canonical s t true ∨ p = canonical s t false := by
  have hs := canonical_spec s t
  have hb := h.2 _ hs.1
  have hm := short_mem (Nat.le_trans hb hs.2)
  exact (by decide : ∀ s t : Vertex, ∀ p ∈ candidates, finish s p = t →
    p.length ≤ (canonical s t true).length →
    p = canonical s t true ∨ p = canonical s t false) s t p hm h.1 hb

private def scheme (b₀ b₁ : Bool) (s t : Vertex) : Route :=
  let d := if s = 0 then b₀ else if s = 1 then b₁ else if s = 2 then !b₀ else !b₁
  canonical s t d

private theorem choices_eq (π : Choices) (h : ∀ s t, Shortest s t (π s t))
    (hs : Symmetric π) : ∃ b₀ b₁, π = scheme b₀ b₁ := by
  have h02 := shortest_eq 0 2 _ (h 0 2)
  have h13 := shortest_eq 1 3 _ (h 1 3)
  have extend (b₀ b₁ : Bool) (h₀ : π 0 2 = [b₀,b₀]) (h₁ : π 1 3 = [b₁,b₁]) :
      π = scheme b₀ b₁ := by
    have h₂ : π 2 0 = [!b₀,!b₀] := by rw [hs 0 2, h₀]; rfl
    have h₃ : π 3 1 = [!b₁,!b₁] := by rw [hs 1 3, h₁]; rfl
    funext s t
    obtain ha | ha := shortest_eq s t _ (h s t)
    all_goals
      apply ha.trans
      apply (by decide : ∀ s t : Vertex, ∀ b₀ b₁ d : Bool,
        (s = 0 → t = 2 → canonical s t d = [b₀,b₀]) →
        (s = 1 → t = 3 → canonical s t d = [b₁,b₁]) →
        (s = 2 → t = 0 → canonical s t d = [!b₀,!b₀]) →
        (s = 3 → t = 1 → canonical s t d = [!b₁,!b₁]) →
        canonical s t d = scheme b₀ b₁ s t) s t b₀ b₁ _
      all_goals intro he hf; subst s; subst t; first | exact ha.symm.trans h₀ | exact ha.symm.trans h₁ | exact ha.symm.trans h₂ | exact ha.symm.trans h₃
  rcases h02 with h02 | h02 <;> rcases h13 with h13 | h13
  · exact ⟨true,true,extend _ _ h02 h13⟩
  · exact ⟨true,false,extend _ _ h02 h13⟩
  · exact ⟨false,true,extend _ _ h02 h13⟩
  · exact ⟨false,false,extend _ _ h02 h13⟩

/-- Theorem 37. On C₄ every symmetric selection of shortest paths fails
single-edge restoration. The quantifier ranges over arbitrary route functions. -/
theorem theorem37 (π : Choices) (h : ∀ s t, Shortest s t (π s t))
    (hs : Symmetric π) : ¬ Restorable π := by
  obtain ⟨b₀,b₁,rfl⟩ := choices_eq π h hs
  obtain ⟨a, ha⟩ := (by decide : ∀ b₀ b₁ : Bool, ∃ a : Vertex,
    let b := step a true
    finish a [false,false,false] = b ∧ avoids a b a [false,false,false] = true ∧
    ∀ x : Vertex, avoids a b a (scheme b₀ b₁ a x ++ reverse (scheme b₀ b₁ b x)) = false) b₀ b₁
  intro hr
  obtain ⟨x,hx⟩ := hr a (step a true) a (step a true) (Or.inl rfl)
    ⟨[false,false,false],ha.1,ha.2.1⟩
  have ht := hx.2.1
  rw [ha.2.2 x] at ht
  contradiction

end RestorableShortestPaths.CycleFour
