import LocalError.Unit

noncomputable section
namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} {N : Network V}

structure Split (N : Network V) where
  u : V
  v : V
  edge : N.G.Adj u v
  a : ℝ
  b : ℝ
  leftPos : 0 < a
  rightPos : 0 < b
  total : a + b = N.w s(u,v)

namespace Split
variable (D : N.Split)

def Adj : Option V → Option V → Prop
  | some x, some y => N.G.Adj x y ∧ s(x,y) ≠ s(D.u,D.v)
  | some x, none | none, some x => x = D.u ∨ x = D.v
  | none, none => False

def graph : SimpleGraph (Option V) where
  Adj := D.Adj
  symm := by
    constructor
    rintro (_|x) (_|y) h <;> try exact h
    exact ⟨h.1.symm,fun e => h.2 (Sym2.eq_swap.trans e)⟩
  loopless := by
    constructor
    rintro (_|x) h
    · exact h
    · exact h.1.ne rfl

variable [DecidableEq V]

def piece (x : V) : ℝ := if x = D.u then D.a else D.b

theorem piece_pos (x : V) : 0 < D.piece x := by
  unfold piece
  split
  · exact D.leftPos
  · exact D.rightPos

def price : Option V → Option V → ℝ
  | some x, some y => N.w s(x,y)
  | some x, none | none, some x => D.piece x
  | none, none => 1

def net : Network (Option V) where
  G := D.graph
  w := Sym2.lift ⟨D.price,by
    rintro (_|x) (_|y) <;> try rfl
    exact congrArg N.w Sym2.eq_swap⟩
  pos := by
    intro e
    induction e using Sym2.ind with
    | _ x y =>
      rw [Sym2.lift_mk]
      cases x <;> cases y
      · exact zero_lt_one
      · exact D.piece_pos _
      · exact D.piece_pos _
      · exact N.pos _

@[simp] theorem oldPrice (e : Sym2 V) : D.net.w (e.map some) = N.w e := by
  induction e using Sym2.ind with | _ x y => rfl

@[simp] theorem left : D.net.w s(some D.u,none) = D.a := by
  change D.piece D.u = _
  simp [piece]

@[simp] theorem right : D.net.w s(some D.v,none) = D.b := by
  change D.piece D.v = _
  simp [piece,D.edge.ne.symm]

abbrev mid (x : V) : Sym2 (Option V) := s(some x,none)
abbrev e := s(D.u,D.v)
def rest (H : Finset (Sym2 V)) := (H.erase D.e).image (Sym2.map some)
def expand (H : Finset (Sym2 V)) :=
  insert (mid D.u) (insert (mid D.v) (D.rest H))

omit [DecidableEq V] in
theorem different : mid D.u ≠ mid D.v := by simp [mid,D.edge.ne]

omit [DecidableEq V] in
theorem separate (x : V) (e : Sym2 V) : e.map some ≠ mid x := by
  induction e using Sym2.ind with | _ y z => simp [mid]

theorem notRest (x : V) (H : Finset (Sym2 V)) : mid x ∉ D.rest H := by
  intro h
  obtain ⟨f,_,he⟩ := mem_image.mp h
  exact separate x f he

theorem oldMem (H : Finset (Sym2 V)) (f : Sym2 V) :
    f.map some ∈ D.expand H ↔ f ≠ D.e ∧ f ∈ H := by
  simp only [expand,mem_insert,separate,false_or,rest]
  rw [mem_image,← mem_erase]
  exact ⟨fun ⟨g,hg,he⟩ => (Sym2.map.injective (Option.some_injective _) he) ▸ hg,
    fun hf => ⟨f,hf,rfl⟩⟩

theorem valid {H : Finset (Sym2 V)} (h : N.Valid H) : D.net.Valid (D.expand H) := by
  intro f hf
  simp only [expand,mem_insert,rest,mem_image,mem_erase] at hf
  rcases hf with rfl|rfl|⟨g,⟨hne,hg⟩,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  induction g using Sym2.ind with
  | _ x y => exact And.intro (N.G.mem_edgeSet.mp (h _ hg)) hne

theorem sumExpand {M : Type} [AddCommMonoid M] (g : ℝ → M) (H : Finset (Sym2 V)) :
    (∑ f ∈ D.expand H, g (D.net.w f)) =
      g D.a + (g D.b + ∑ f ∈ H.erase D.e, g (N.w f)) := by
  rw [expand,sum_insert (by simp [D.different,D.notRest]),sum_insert (D.notRest _ _),rest,
    sum_image (Sym2.map.injective (Option.some_injective _)).injOn]
  simp [mid]

theorem weightExpand {H : Finset (Sym2 V)} (he : D.e ∈ H) :
    D.net.weight (D.expand H) = N.weight H := by
  have h := D.sumExpand id H
  simp only [id_eq] at h
  unfold weight
  rw [h,← add_assoc,D.total,add_comm]
  exact sum_erase_add _ _ he

end Split
end LocalError.Network
