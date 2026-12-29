import Restoration.Ordered

/-! Private proof repair for both orientations in Lemma 25. Costs count
the actual distance work of the nested expression, sharing the outer
leg between the two orientations of the inner edge. -/
namespace Restoration.Ordered
open Finset
noncomputable section

variable {V E : Type} [DecidableEq E] [DecidableEq V] [Fintype E] [Fintype V]
  {G : Graph V E} {F : Finset E} {x y : V} {e b : E}

theorem free_spec (G : Graph V E) (F : Finset E) :
    Solves (Work.ask G F) (Free G F) := by
  intro x y
  have eq := (Work.ask_spec G F x y).1
  constructor
  · intro r hr
    rw [eq] at hr
    exact (Relax.table G F).attained hr
  · rintro r ⟨S,w,ok⟩
    rw [eq]
    exact (Relax.table G F).best w ok

theorem through (G : Graph V E) (ok : e ∉ F) :
    Solves (via G e (Work.ask G F) (Work.ask G F)) (Uses G F e) := by
  intro x y
  exact (via_spec (free_spec G F) (free_spec G F) G e x y).congr (uses_iff ok)

/-- From x, take a clean path to b, then visit e in the unrestricted suffix. -/
def later (G : Graph V E) (F : Finset E) (x y : V) (e b : E) :=
  via G b (Work.ask G F) (via G e (Work.ask G ∅) (Work.ask G ∅)) x y

/-- Visit e before b. Both legs flanking e must avoid every edge in F.
The e traversal itself is allowed here only under the guard in formula. -/
def earlier (G : Graph V E) (F : Finset E) (x y : V) (e b : E) :=
  via G b (via G e (Work.ask G F) (Work.ask G F)) (Work.ask G ∅) x y

def formula (G : Graph V E) (F : Finset E) (x y : V) (e b : E) : Cost :=
  if b = e then via G b (Work.ask G F) (Work.ask G ∅) x y
  else if e ∈ F then later G F x y e b
  else choose (later G F x y e b) (earlier G F x y e b)

theorem exact_minimum (hb : b ∈ F) (e : E) (x y : V) :
    Exact (formula G F x y e b) (Forced G F x y e b) := by
  unfold formula
  split
  · next h =>
    subst e
    exact (via_spec (free_spec G F) (free_spec G ∅) G b x y).congr (same_case hb)
  next ne =>
    have post : Exact (later G F x y e b)
        (Splice G b (Free G F) (Uses G ∅ e) x y) :=
      via_spec (free_spec G F) (through G (e := e) (by simp)) G b x y
    split
    · next he =>
      apply post.congr
      intro d
      rw [← orders hb ne]
      refine ⟨Or.inl,?_⟩
      rintro (h|⟨u,v,_,_,_,⟨_,_,ok,hit⟩,_⟩)
      · exact h
      exact (disjoint_left.mp ok hit he).elim
    · next he =>
      have pre : Exact (earlier G F x y e b)
          (Splice G b (Uses G F e) (Free G ∅) x y) :=
        via_spec (through G he) (free_spec G ∅) G b x y
      exact (post.choose pre).congr (orders hb ne)

/-- No finite candidate is equivalent to absence of a qualifying walk. -/
theorem unreachable (hb : b ∈ F) (e : E) (x y : V) :
    (formula G F x y e b).1 = none ↔ ¬ ∃ d, Forced G F x y e b d := by
  have h := exact_minimum (G := G) hb e x y
  constructor
  · rintro eq ⟨d,p⟩
    obtain ⟨a,ha,_⟩ := h.2 d p
    rw [eq] at ha
    contradiction
  · intro no
    cases eq : (formula G F x y e b).1 with
    | none => rfl
    | some d => exact (no ⟨d,h.1 _ eq⟩).elim

def below (c : Cost) (d : ℝ) : Prop :=
  match c.1 with
  | some a => a < d
  | none => False

theorem criterion (hb : b ∈ F) (e : E) (x y : V) (d : ℝ) :
    Base G F x y d e b ↔ below (formula G F x y e b) d := by
  have h := exact_minimum (G := G) hb e x y
  rw [threshold]
  unfold below
  constructor
  · rintro ⟨r,p,lt⟩
    obtain ⟨a,eq,le⟩ := h.2 _ p
    rw [eq]
    exact le.trans_lt lt
  · cases eq : (formula G F x y e b).1 with
    | none => exact False.elim
    | some d => exact fun lt => ⟨d,h.1 _ eq,lt⟩

def requests (F : Finset E) (e b : E) : ℕ :=
  if b = e then 4 else if e ∈ F then 10 else 20

theorem formula_work (G : Graph V E) (F : Finset E) (x y : V) (e b : E) :
    (formula G F x y e b).2 =
      requests F e b * Work.distTime (Fintype.card V) (Fintype.card E) := by
  have w := fun (D : Finset E) (u v : V) => (Work.ask_spec G D u v).2
  have inner := fun D => via_work (w D) (w D) G e
  have l := via_work (w F) (inner ∅) G b x y
  have r := via_work (inner F) (w ∅) G b x y
  unfold formula requests
  split
  · rw [via_work (w F) (w ∅)]
    omega
  split
  · unfold later
    rw [l]
    omega
  · simp only [choose,later,earlier,l,r]
    omega

/-- Full p.16 decision theorem, for every generating edge. No hypothesis
about the generator's deletion set is required. -/
theorem lemma25_general (hb : b ∈ F) (e : E) (x y : V) (d : ℝ) :
    let l := formula G F x y e b
    let r := formula G F y x e b
    (Base G F x y d e b ↔ below l d) ∧ (Base G F y x d e b ↔ below r d) ∧
      l.2 + r.2 ≤ 40 * Work.distTime (Fintype.card V) (Fintype.card E) := by
  refine ⟨criterion hb e _ _ _,criterion hb e _ _ _,?_⟩
  rw [formula_work,formula_work,← Nat.add_mul]
  apply Nat.mul_le_mul_right
  unfold requests
  split
  · decide
  split <;> decide

/-- On Algorithm 1's active rectangle even the earlier price suffices. -/
theorem active_entry (hb : b ∈ F) (he : e ∈ F) (x y : V) (d : ℝ) :
    let z := Work.entry G F x y d e b
    let a := formula G F x y e b
    (below a d ↔ z.1) ∧ a.2 ≤ z.2 := by
  refine ⟨(criterion hb e _ _ _).symm.trans (Work.test25 hb he _ _ _).1,?_⟩
  rw [formula_work,(Work.entry_spec _ _ _ _ _ _ _).2]
  apply Nat.mul_le_mul_right
  unfold requests entryQueries
  split
  · decide
  decide

open scoped Classical

theorem active_row (he : e ∈ F) (x y : V) (d : ℝ) :
    F.filter (fun b => below (formula G F x y e b) d) = Work.row G F x y d e := by
  ext b
  rw [Work.row,mem_filter,mem_filter]
  exact ⟨fun h => ⟨h.1,(active_entry h.1 he _ _ _).1.mp h.2⟩,
         fun h => ⟨h.1,(active_entry h.1 he _ _ _).1.mpr h.2⟩⟩

end
end Restoration.Ordered

