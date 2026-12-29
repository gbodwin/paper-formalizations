import PathDiscrepancy.StripGraph
import PathDiscrepancy.Join

/-! Traverse a straight original edge along any selected set of vertical
cuts. Each compressed edge charges W once per original cut interval. -/
namespace PathDiscrepancy.Grid
open Ordered Finset
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C : Finset R} {ψ : ℕ → R} {e : Edge} {x y z : C}

def sectionOf (ψ : ℕ → R) (e : Edge) (B : Site C → Prop) (p q : Site C) :=
  inside e p.1 q.1 ∧ p = mark ψ e p.1 ∧ q = mark ψ e q.1 ∧ nextCut B ψ e p.1 q.1

def tariff (W : R) (p q : Site C) := energy p q + |(level q:R) - level p| * W

omit [IsStrictOrderedRing R] in
theorem tariff_symm (W : R) (p q : Site C) : tariff W p q = tariff W q p := by
  rw [tariff,tariff,energy_symm p q,abs_sub_comm]

theorem tariff_add (ψ : ℕ → R) (e : Edge) (W : R) (xz : x.val < z.val) (zy : z.val < y.val) :
    tariff W (mark ψ e x) (mark ψ e z) + tariff W (mark ψ e z) (mark ψ e y) =
      tariff W (mark ψ e x) (mark ψ e y) := by
  have a : (level (mark ψ e x):R) < level (mark ψ e z) :=
    Nat.cast_lt.mpr (rank_strict x.property xz)
  have b : (level (mark ψ e z):R) < level (mark ψ e y) :=
    Nat.cast_lt.mpr (rank_strict z.property zy)
  unfold tariff
  rw [energy_mark ψ e xz,energy_mark ψ e zy,energy_mark ψ e (xz.trans zy),
    abs_of_pos (sub_pos.mpr a),abs_of_pos (sub_pos.mpr b),abs_of_pos (sub_pos.mpr (a.trans b))]
  ring

theorem itinerary (ψ : ℕ → R) (e : Edge) (B : Site C → Prop) (W : R)
    (h : inside e x y) (bx : B (mark ψ e x)) (by' : B (mark ψ e y)) :
    ∃ p, route (sectionOf ψ e B) (mark ψ e x) (mark ψ e y) p ∧
      cost (tariff W) p = tariff W (mark ψ e x) (mark ψ e y) ∧
      ∀ u ∈ p, u = mark ψ e u.1 ∧ x.val ≤ u.1.val ∧ u.1.val ≤ y.val ∧ B u := by
  generalize bound : rank C y.val - rank C x.val = n
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    by_cases gap : ∀ z : C, x.val < z.val → z.val < y.val → ¬ B (mark ψ e z)
    · have step : sectionOf ψ e B (mark ψ e x) (mark ψ e y) :=
        ⟨h,rfl,rfl,bx,by',gap⟩
      refine ⟨[mark ψ e x,mark ψ e y],⟨rfl,rfl,List.isChain_cons_cons.mpr
        ⟨step,.singleton _⟩⟩,by simp [cost],?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact ⟨rfl,le_rfl,h.2.1.le,bx⟩
      · rw [List.mem_singleton.mp hu]
        exact ⟨rfl,h.2.1.le,le_rfl,by'⟩
    push Not at gap
    obtain ⟨z,hxz,hzy,bz⟩ := gap
    have xa := rank_strict x.property hxz
    have za := rank_strict z.property hzy
    have a : inside e x z := ⟨h.1,hxz,hzy.le.trans h.2.2⟩
    have b : inside e z y := ⟨h.1.trans hxz.le,hzy,h.2.2⟩
    obtain ⟨p,hp,cp,sp⟩ := ih (rank C z.val - rank C x.val) (by omega) a bx bz rfl
    obtain ⟨q,hq,cq,sq⟩ := ih (rank C y.val - rank C z.val) (by omega) b bz by' rfl
    refine ⟨glue p q,route_glue hp hq,?_,?_⟩
    · rw [cost_glue _ hp hq,cp,cq,tariff_add _ _ _ hxz hzy]
    intro u hu
    rcases (mem_glue hp hq u).mp hu with mem|mem
    · obtain ⟨m,l,r,k⟩ := sp u mem
      exact ⟨m,l,r.trans hzy.le,k⟩
    · obtain ⟨m,l,r,k⟩ := sq u mem
      exact ⟨m,hxz.le.trans l,r,k⟩

omit [IsStrictOrderedRing R] in
theorem section_route {E : Finset Edge} {B : Site C → Prop} {p : List (Site C)}
    {u v : Site C} (he : e ∈ E) (h : route (sectionOf ψ e B) u v p) :
    route (network E ψ B) u v p :=
  ⟨h.1,h.2.1,h.2.2.imp (fun {_ _} a => .inl ⟨e,he,a⟩)⟩

end PathDiscrepancy.Grid
