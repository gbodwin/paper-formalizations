import PathDiscrepancy.Traverse
import PathDiscrepancy.Splice

/-! Remark 6.4. Expand every edge of the retained drawing back to all
vertical cuts and preserve the total shifted weight in either direction. -/
namespace PathDiscrepancy.Grid
open Ordered Drawing
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C : Finset R} {E : Finset Edge} {ψ : ℕ → R} {e : Edge}
variable {x y : C} {K : Finset (Site C)} {p q : Site C}

abbrev compressed (E : Finset Edge) (ψ : ℕ → R) (K : Finset (Site C)) :=
  network E ψ (· ∈ K)

def shifted (W : R) (p q : Site C) := energy p q + W

theorem shifted_eq (W : R) (h : expanded E ψ p q) : shifted W p q = tariff W p q := by
  have unit : |(level q : R) - level p| = 1 := by
    rcases (strips C ψ E).layers p q h with eq|eq
    · rw [eq,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,abs_one]
    · rw [abs_sub_comm,eq,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,abs_one]
  rw [shifted,tariff,unit,one_mul]

theorem cost_shifted (W : R) {r : List (Site C)} (h : r.IsChain (expanded E ψ)) :
    cost (shifted W) r = cost (tariff W) r := by
  induction r using List.twoStepInduction with
  | nil => rfl
  | singleton => rfl
  | cons_cons u v t _ ih =>
    obtain ⟨uv,tail⟩ := List.isChain_cons_cons.mp h
    change shifted W u v + cost (shifted W) (v::t) =
      tariff W u v + cost (tariff W) (v::t)
    rw [shifted_eq W uv,ih v tail]

theorem restore (W : R) (he : e ∈ E) (span : inside e x y) (gap : nextCut (· ∈ K) ψ e x y) :
    ∃ r, route (expanded E ψ) (mark ψ e x) (mark ψ e y) r ∧
      retain K r = [mark ψ e x,mark ψ e y] ∧
      cost (shifted W) r = tariff W (mark ψ e x) (mark ψ e y) := by
  obtain ⟨r,h,c,all⟩ := itinerary ψ e (fun _ => True) W span trivial trivial
  have a := section_route he h
  have inc : r.IsChain (fun u v => level u < level v) := by
    apply h.2.2.imp
    intro u v uv
    have eq := next_level (E := E) (ψ := ψ) (p := u) (q := v) ⟨e,he,uv⟩
    omega
  refine ⟨r,a,?_,(cost_shifted W a.2.2).trans c⟩
  have ne : mark ψ e x ≠ mark ψ e y :=
    fun eq => span.2.1.ne (congrArg (fun u : Site C => u.1.val) eq)
  apply just_ends a (increasing_nodup level r inc) gap.1 gap.2.1 ne
  intro u hu ku
  obtain ⟨m,l,g,_⟩ := all u hu
  rcases l.eq_or_lt with eq|lt
  · exact .inl (m.trans (congrArg (mark ψ e) (Subtype.ext eq.symm)))
  rcases g.eq_or_lt with eq|gt
  · exact .inr (m.trans (congrArg (mark ψ e) (Subtype.ext eq)))
  exact (gap.2.2 u.1 lt gt (m ▸ ku)).elim

theorem suppression (E : Finset Edge) (ψ : ℕ → R) (K : Finset (Site C)) (W : R) :
    Substitution (expanded E ψ) (compressed E ψ K) (shifted W) (tariff W) K := by
  have ends : ∀ p q, segment E ψ (· ∈ K) p q → p ∈ K ∧ q ∈ K := by
    rintro p q ⟨e,_,_,mp,mq,hp,hq,_⟩
    exact ⟨mp.symm ▸ hp,mq.symm ▸ hq⟩
  have go : ∀ p q, segment E ψ (· ∈ K) p q →
      ∃ r, route (expanded E ψ) p q r ∧ retain K r = [p,q] ∧
        cost (shifted W) r = tariff W p q := by
    rintro p q ⟨e,he,span,mp,mq,gap⟩
    rw [mp,mq]
    exact restore W he span gap
  constructor
  · intro p q h
    exact h.elim (ends p q) (fun rev => (ends q p rev).symm)
  intro p q h
  rcases h with h|h
  · exact go _ _ h
  obtain ⟨r,a,f,c⟩ := go _ _ h
  refine ⟨r.reverse,route_reverse (fun _ _ z => Or.symm z) a,?_,?_⟩
  · unfold retain at *
    rw [List.filter_reverse,f]
    rfl
  · rw [cost_reverse _ (fun x y => by rw [shifted,shifted,energy_symm x y]),c,tariff_symm]

end PathDiscrepancy.Grid
