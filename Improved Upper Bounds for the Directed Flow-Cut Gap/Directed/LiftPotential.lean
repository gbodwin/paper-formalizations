import Directed.EmitRelease
namespace Directed.Potential
open Finset Witness
variable {V K : Type} [Fintype V] [LinearOrder V] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {G : V → V → Prop} [DecidableRel G]
    {U : Finset V} {a b : V} {B : K} {x d : V → K}

def restore (U : Finset V) (x : V → K) (i : V) := if i ∈ U then x i else 1

def limit (G : V → V → Prop) [DecidableRel G] (a i : V) : K :=
  if i = a ∨ G a i then 0 else 1

structure Cover (G : V → V → Prop) (U : Finset V) (a b : V) (B : K) (x : V → K) : Prop where
  lo : ∀ i, 0 ≤ x i
  cap : ∀ i, x i ≤ 4*B
  far : Far G (restore U x) a b

structure Shape (G : V → V → Prop) [DecidableRel G] (U : Finset V)
    (a b : V) (B : K) (x d : V → K) : Prop where
  lo : ∀ i, 0 ≤ x i
  cap : ∀ i, x i ≤ 4*B
  nn : ∀ i, 0 ≤ d i
  start : ∀ i, d i ≤ limit G a i
  arc : ∀ i j, i ∈ U → G i j → d j ≤ d i + x i
  last : 1 ≤ d b

omit [Fintype V] in
theorem restored (h : ∀ i, 0 ≤ x i) (i : V) : 0 ≤ restore U x i := by
  unfold restore
  split
  · exact h _
  exact zero_le_one

omit [Fintype V] [LinearOrder V] in
theorem pay {w : V → K} {l : List V} {t : K} (h : Progress d w t l) :
    1 ≤ t + (l.map w).sum := by
  induction l generalizing t with
  | nil => simpa [Progress] using h
  | cons i l ih =>
    rw [Progress] at h
    rw [List.map_cons,List.sum_cons,← add_assoc]
    exact (ih h.2).trans (by gcongr; exact h.1)

omit [Fintype V] [DecidableRel G] in
theorem label_far {w : V → K} (h : Label G w d a b) (hw : ∀ i, 0 ≤ w i) : Far G w a b := by
  intro S c
  obtain ⟨l,⟨p,nd,_⟩,s⟩ := c.simple
  have t := pay (h.progress hw p)
  rw [zero_add,← List.sum_toFinset w nd] at t
  exact t.trans (sum_le_sum_of_subset_of_nonneg
    (fun i hi => s i (List.mem_toFinset.mp hi)) (fun i _ _ => hw i))

omit [Fintype V] in
theorem Shape.label (h : Shape G U a b B x d) : Label G (restore U x) d a b := by
  have hi (j) : d j ≤ 1 := (h.start j).trans (by unfold limit; split <;> simp)
  refine ⟨h.nn,hi,?_,fun j e => by simpa [limit,e] using h.start j,h.last,?_⟩
  · intro i j e
    unfold restore
    split
    · exact h.arc i j (by assumption) e
    exact (hi j).trans (le_add_of_nonneg_left (h.nn i))
  rintro rfl
  have z : d a ≤ 0 := by simpa [limit] using h.start a
  exact zero_lt_one.not_ge (h.last.trans z)

omit [Fintype V] in
theorem Shape.project (h : Shape G U a b B x d) : Cover G U a b B x :=
  ⟨h.lo,h.cap,label_far h.label (restored h.lo)⟩

theorem Cover.extend (h : Cover G U a b B x) :
    Shape G U a b B x (Program.metric G (restore U x) a) := by
  have n := restored (U:=U) h.lo
  have z := Program.metric_label n h.far
  refine ⟨h.lo,h.cap,z.lo,?_,?_,z.last⟩
  · intro j
    unfold limit
    split
    next p =>
      rcases p with rfl|e
      · simpa using Program.metric_le n (.refl j : Can G ∅ j j)
      exact z.first j e
    exact z.hi _
  intro i j m c
  simpa [restore,m] using z.edge i j c

theorem projection : Cover G U a b B x ↔ ∃ d, Shape G U a b B x d :=
  ⟨fun h => ⟨_,h.extend⟩,fun ⟨_,h⟩ => h.project⟩
end Directed.Potential
