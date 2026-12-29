import ReachabilityPreservers.ShortSize
namespace ReachabilityPreservers.MDGC.Sparse
open ReachabilityPreservers.Short
open ReachabilityPreservers.Short.LP
variable {V : Type*} [LinearOrder V] [Fintype V]

abbrev Record (T : Tree V) (Q : Graph V) := Code (Column T Q) (Index T Q)
variable {T : Tree V} {Q : Graph V}

def readTree (p : Record T Q) :=
  fill (unpack (primal (LP.decode p))).gate [] T

theorem minimum (fixed : shape T = T) {p : Record T Q}
    (ok : (matrix T Q).accept p = true) :
    Optimal T (readTree p) Q ∧ bill (readTree p) = LP.cost p := by
  obtain ⟨h,e,w⟩ := sound (checked ok)
  let x := primal (LP.decode p)
  have a := unpacked x
  refine ⟨⟨⟨(fill_shape _ _ _).trans fixed,project ((equivalence a).mp h)⟩,?_⟩,
    (amount_eq a).symm.trans e⟩
  rintro y ⟨u,v,m⟩
  obtain ⟨g,rfl⟩ := realized u
  have b := packed (actual T g) (supportSet T Q)
  have r := w _ ((equivalence b).mpr ((lift_iff _ _ _).mpr ⟨v,m⟩))
  exact (amount_eq a).symm.le.trans (e.le.trans (r.trans (amount_eq b).le))

def sizeBits (T : Tree V) (Q : Graph V) :=
  LP.budget (Fintype.card (Column T Q)) (Fintype.card (Index T Q)) (ceiling T Q)

def inspect (T : Tree V) (Q : Graph V) (p : Record T Q) : Bool :=
  decide (∀ i, p i ≤ 2^sizeBits T Q) && (matrix T Q).accept p

theorem exact_iff (fixed : shape T = T) :
    (∃ p, inspect T Q p = true) ↔ 1 ≤ funds T Q := by
  constructor
  · rintro ⟨p,h⟩
    rw [inspect,Bool.and_eq_true] at h
    exact (can_tree fixed).mp ⟨_,(minimum fixed h.2).1.1⟩
  intro m
  obtain ⟨p,h,k⟩ := short (dimensions T Q).2.2 ((feasible_iff _ _ fixed).mpr m) nonnegative
  refine ⟨p,?_⟩
  rw [inspect,Bool.and_eq_true]
  exact ⟨decide_eq_true k,h⟩

theorem certificate (fixed : shape T = T) {p : Record T Q}
    (h : inspect T Q p = true) :
    let w := sizeBits T Q
    w ≤ poly (ceiling T Q) ∧
    Optimal T (readTree p) Q ∧ bill (readTree p) = LP.cost p ∧
    (∀ i, Run.Width w (primal (LP.decode p) i)) ∧
    (∀ j, Run.Width w (dual (LP.decode p) j)) ∧ Run.Width w (LP.cost p) := by
  obtain ⟨a,b,c⟩ := dimensions T Q
  rw [inspect,Bool.and_eq_true] at h
  obtain ⟨u,v⟩ := h
  obtain ⟨d,e⟩ := minimum fixed v
  have g := of_decide_eq_true v
  exact ⟨(lengths a b).1,d,e,widths g.1 (of_decide_eq_true u)⟩

end ReachabilityPreservers.MDGC.Sparse
