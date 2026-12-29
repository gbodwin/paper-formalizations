import PartialEFT.Levels

namespace PartialEFT.Incidence
open Finset
variable {L R E : Type} [Fintype L] [Fintype R] [Fintype E]
  [DecidableEq L] [DecidableEq R] {I : Incidence L R E} {q : ℕ}

/-- Local data in the dual orientation of a generalized octagon
of order (q,q²). No assumptions on numbers of vertices, edges or cycles. -/
structure LocalOrder (I : Incidence L R E) (q : ℕ) : Prop where
  point : Nonempty L
  atPoint : Regular I.point (q+1)
  atLine : Regular I.line (q^2+1)
  layers : ∀ o, Nonempty (I.Layers o)

def series (q : ℕ) := 1+q^3+q^6+q^9

theorem order_counts (h : I.LocalOrder q) :
    Fintype.card L = (q^2+1)*series q ∧ Fintype.card R = (q+1)*series q ∧
    Fintype.card E = (q^2+1)*(q+1)*series q ∧ I.Girth16 := by
  obtain ⟨o⟩ := h.point
  obtain ⟨D⟩ := h.layers o
  have r : Fintype.card R = (q+1)*series q := D.lines h.atPoint h.atLine
  have a := h.atPoint.edges univ
  have b := h.atLine.edges univ
  simp only [mem_univ,filter_true,card_univ,r] at a b
  refine ⟨Nat.eq_of_mul_eq_mul_right (by omega : 0 < q+1) ?_,r,b.trans (by ring),rooted_girth h.layers⟩
  rw [← a,b]
  ring

theorem order_data (h : I.LocalOrder q) (pos : 0 < q) : I.FullData q 8 := by
  obtain ⟨l,r,_,g⟩ := order_counts h
  have sq : 1 ≤ q^2 := Nat.one_le_pow _ _ pos
  have u : q^9 ≤ series q := by unfold series; omega
  have v : series q ≤ 4*q^9 := by
    have a := Nat.pow_le_pow_right pos (by decide : 3 ≤ 9)
    have b := Nat.pow_le_pow_right pos (by decide : 6 ≤ 9)
    have c := Nat.one_le_pow 9 q pos
    unfold series
    omega
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · rw [l]
    exact (show q^11 = q^2*q^9 by ring).le.trans (Nat.mul_le_mul (by omega) u)
  · rw [l]
    exact (Nat.mul_le_mul (by omega : q^2+1 ≤ 2*q^2) v).trans (le_of_eq (by ring))
  · rw [r]
    exact (Nat.mul_le_mul (by omega : q+1 ≤ 2*q) v).trans (le_of_eq (by ring))
  · intro x
    exact ⟨univ.filter (fun e => I.point e = x),by rw [h.atPoint x]; omega,
      fun _ he => (mem_filter.mp he).2⟩
  · rintro j _ _ ⟨e,p,w,_,miss,b⟩
    have := g e p w miss
    omega
  · rw [r]
    exact (show q^10 = q*q^9 by ring).le.trans (Nat.mul_le_mul (by omega) u)
  · intro x S m
    have b : S ⊆ univ.filter (fun e => I.point e = x) := fun _ e =>
      mem_filter.mpr ⟨mem_univ _,m _ e⟩
    exact (card_le_card b).trans (by rw [h.atPoint x]; omega)
  · intro y
    refine ⟨univ.filter (fun e => I.line e = y),by simp,?_⟩
    rw [h.atLine y]
    omega

/-- Domain of the cited geometric family. Wilson's points become lines
and his lines become points in this orientation. -/
def fieldSize (i : ℕ) := 2*4^i

def Geometry : Prop :=
  ∀ i : ℕ, ∃ (L R E : Type) (_ : Fintype L) (_ : Fintype R) (_ : Fintype E)
    (_ : DecidableEq L) (_ : DecidableEq R) (I : Incidence L R E), I.LocalOrder (fieldSize i)

theorem field_eq (i : ℕ) : fieldSize i = 2^(2*i+1) := by
  rw [pow_succ,pow_mul,mul_comm]
  rfl

theorem field_ge (i : ℕ) : i+2 ≤ fieldSize i := by
  induction i with
  | zero => decide
  | succ i ih =>
    have : fieldSize (i+1) = fieldSize i * 4 := by unfold fieldSize; rw [pow_succ,mul_assoc]
    omega

theorem Geometry.ree (geo : Geometry) : ReeTits 8 := by
  intro t
  obtain ⟨X,Y,A,ix,iy,ia,dx,dy,J,h⟩ := geo t
  have := field_ge t
  exact ⟨_,by omega,by omega,X,Y,A,ix,iy,ia,J,(order_data h (by omega)).toData⟩

end PartialEFT.Incidence
