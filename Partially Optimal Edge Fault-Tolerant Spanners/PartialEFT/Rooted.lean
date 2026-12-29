import PartialEFT.Joint

namespace PartialEFT
namespace Graph
variable {V E : Type} {G : Graph V E} {x y z : V} {e d : E} {p : List E}

/-- Levels in the ball of radius seven have a unique edge to the previous level. -/
structure Grading (G : Graph V E) (h : V → ℕ) : Prop where
  step : ∀ {e s t}, G.Link e s t → h s + 1 = h t ∨ h t + 1 = h s
  prev : ∀ {x y z e d}, G.Link e x y → G.Link d y z → h x + 1 = h y →
    h z + 1 = h y → h y < 8 → e = d

variable {h : V → ℕ}

theorem descent (g : G.Grading h) (w : G.Walk x z p) : h x ≤ h z + p.length := by
  induction w with
  | nil => simp
  | cons l _ ih =>
    have := g.step l
    rw [List.length_cons]
    omega

theorem other (l : G.Link e x y) (r : G.Link e x z) : y = z := by
  rcases l with ⟨a,b⟩|⟨a,b⟩ <;> rcases r with ⟨c,d⟩|⟨c,d⟩
  · exact b.symm.trans d
  · exact (G.loopless e (a.trans d.symm)).elim
  · exact (G.loopless e (c.trans b.symm)).elim
  · exact a.symm.trans c

theorem outward (g : G.Grading h) (w : G.Walk x z (e::p)) (s : G.Simple x z (e::p))
    (l : G.Link e x y) (first : h x + 1 = h y) (short : h y + p.length < 15)
    (last : h z = 1) : h y + p.length = 1 := by
  induction p generalizing x y e with
  | nil =>
    cases w with
    | cons j t =>
      cases t
      have eq : y = z := other l j
      simp [eq,last]
  | cons d p ih =>
    cases w with
    | @cons _ u _ _ _ j t =>
      have eq : y = u := other l j
      subst u
      have b := descent g t
      rw [List.length_cons] at short b ⊢
      have simple : G.Simple y z (d::p) := by
        rintro a r c v eq i k m
        exact s (e::a) r c v (by simp [eq]) (.cons j i) k m
      cases t with
      | @cons _ v _ _ _ k t =>
        rcases g.step k with up|down
        · have a := ih (.cons k t) simple k up (by omega)
          omega
        · have ed := g.prev j k first down (by omega)
          subst d
          have eq : x = v := other j.symm k
          subst v
          have := s [] [e,e] p x rfl (.nil _) (.cons l k.one) t
          contradiction
end Graph

namespace Incidence
variable {L R E : Type} {I : Incidence L R E}

/-- A distance labelling rooted at one point. No size or girth hypothesis. -/
structure Layers (I : Incidence L R E) (o : L) where
  p : L → ℕ
  r : R → ℕ
  root : ∀ x, p x = 0 ↔ x = o
  even : ∀ x, p x % 2 = 0
  odd : ∀ y, r y % 2 = 1
  pointBound : ∀ x, p x ≤ 8
  lineBound : ∀ y, r y < 8
  step : ∀ e, p (I.point e) + 1 = r (I.line e) ∨ r (I.line e) + 1 = p (I.point e)
  parentP : ∀ x, 0 < p x → p x < 8 →
    ∃! e, I.point e = x ∧ r (I.line e) + 1 = p x
  parentR : ∀ y, ∃! e, I.line e = y ∧ p (I.point e) + 1 = r y

variable {o : L}

theorem Layers.grading (D : I.Layers o) :
    I.graph.Grading (Sum.elim D.p D.r) := by
  constructor
  · rintro e s t (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact D.step e
    · exact (D.step e).symm
  · rintro x y z e d (⟨rfl,rfl⟩|⟨rfl,rfl⟩) k a b c
    · simp only [graph,Graph.Link,Sum.inr.injEq,reduceCtorEq,false_and,
        false_or,Sum.elim_inl,Sum.elim_inr] at k a b c
      obtain ⟨rfl,eq⟩ := k
      exact (D.parentR (I.line e)).unique ⟨rfl,a⟩ ⟨eq,b⟩
    · simp only [graph,Graph.Link,Sum.inl.injEq,reduceCtorEq,and_false,
        or_false,Sum.elim_inl,Sum.elim_inr] at k a b c
      obtain ⟨eq,rfl⟩ := k
      exact (D.parentP (I.point e) (by omega) c).unique ⟨rfl,a⟩ ⟨eq,b⟩

theorem rooted_girth (rooted : ∀ o, Nonempty (I.Layers o)) : I.Girth16 := by
  intro e p w miss
  obtain ⟨D⟩ := rooted (I.point e)
  have a := (D.root _).mpr rfl
  have b : D.r (I.line e) = 1 := by have := D.step e; omega
  obtain ⟨q,t,s,sub⟩ := w.reduce
  have ne : e ∉ q := fun z => miss (sub.subset z)
  have le := sub.length_le
  by_contra! bad
  cases q with
  | nil => cases t
  | cons d q =>
    cases t with
    | @cons _ u _ _ _ l j =>
      have start : Sum.elim D.p D.r (I.graph.left e) = 0 := a
      have second : Sum.elim D.p D.r u = 1 := by have := D.grading.step l; omega
      rw [List.length_cons] at le
      have z := Graph.outward D.grading (.cons l j) s l (by omega) (by omega) b
      have empty : q = [] := List.length_eq_zero_iff.mp (by omega)
      subst q
      cases j
      exact ne (by simp [Graph.Link.unique (e := e) (Or.inl ⟨rfl,rfl⟩) l])
end Incidence
end PartialEFT
