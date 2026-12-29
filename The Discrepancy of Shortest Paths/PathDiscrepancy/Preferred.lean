import PathDiscrepancy.Traverse
/-! Nearest directions on a complete original strip imply nearest directions
on every one of its subintervals. The comparison concerns all original edges
of that strip, including those with other starting vertices. -/
namespace PathDiscrepancy.Grid
open Ordered Drawing
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C : Finset R} {E : Finset Edge} {ψ : ℕ → R} {b : R}
variable {B : Site C → Prop} {p q : Site C} {e f : Edge}

def best (E : Finset Edge) (ψ : ℕ → R) (b : R) (e : Edge) :=
  ∀ f ∈ E, f.1.1 = e.1.1 →
    |grade ψ e - b| ≤ |grade ψ f - b| ∧
      (|grade ψ e - b| = |grade ψ f - b| → grade ψ e = grade ψ f)

def favored (E : Finset Edge) (ψ : ℕ → R) (B : Site C → Prop) (b : R) (p q : Site C) :=
  ∃ e ∈ E, best E ψ b e ∧ sectionOf ψ e B p q

def original (E : Finset Edge) (ψ : ℕ → R) (b : R) (p q : Site C) :=
  ∃ e ∈ E, best E ψ b e ∧ p = mark ψ e p.1 ∧ q = mark ψ e q.1 ∧
     p.1.val = (e.1.1:R) ∧ q.1.val = (e.1.1:R) + 1

omit [IsStrictOrderedRing R] in
theorem favored.segment (h : favored E ψ B b p q) : Grid.segment E ψ B p q := by
  obtain ⟨i,hi,_,h⟩ := h
  exact ⟨i,hi,h⟩

omit [IsStrictOrderedRing R] in
theorem favored.lt (h : favored E ψ B b p q) : level p < level q := by
  obtain ⟨_,_,span,_⟩ := h.segment
  exact rank_strict p.1.property span.2.1

theorem same_strip {x y z u : C} (h : inside e x y) (g : inside f z u)
    (eq : x.val = z.val) : f.1.1 = e.1.1 := by
  have a : f.1.1 < e.1.1 + 1 := by
    apply (Nat.cast_lt (α := R)).mp
    rw [Nat.cast_add,Nat.cast_one]
    exact (g.1.trans_eq eq.symm).trans_lt (h.2.1.trans_le h.2.2)
  have c : e.1.1 < f.1.1 + 1 := by
    apply (Nat.cast_lt (α := R)).mp
    rw [Nat.cast_add,Nat.cast_one]
    exact (h.1.trans_eq eq).trans_lt (g.2.1.trans_le g.2.2)
  omega

omit [IsStrictOrderedRing R] in
theorem segment_grade (h : inside e p.1 q.1) (mp : p = mark ψ e p.1)
    (mq : q = mark ψ e q.1) : rise p q = grade ψ e := by
  rw [mp,mq]
  exact rise_mark _ _ h.2.1

theorem favored.closest (h : favored E ψ (fun _ => True) b p q) :
    Drawing.closest (strips C ψ E) b p q := by
  obtain ⟨e,_,opt,hp,mp,mq,_⟩ := h
  intro u v uv eq up
  obtain ⟨f,hf,hu,mu,mv,_⟩ := forward_expanded uv up
  have layer := same_strip hp hu (congrArg Subtype.val (level_inj eq).symm)
  change |rise p q - b| ≤ |rise u v - b| ∧
    (|rise p q - b| = |rise u v - b| → rise p q = rise u v)
  rw [segment_grade hp mp mq,segment_grade hu mu mv]
  exact opt _ hf layer

theorem original.span (h : original E ψ b p q) :
    ∃ e ∈ E, best E ψ b e ∧ inside e p.1 q.1 ∧ p = mark ψ e p.1 ∧
      q = mark ψ e q.1 ∧ p.1.val = (e.1.1:R) ∧ q.1.val = (e.1.1:R)+1 := by
  obtain ⟨e,he,be,mp,mq,x,y⟩ := h
  exact ⟨e,he,be,by simp [inside,x,y],mp,mq,x,y⟩

end PathDiscrepancy.Grid
