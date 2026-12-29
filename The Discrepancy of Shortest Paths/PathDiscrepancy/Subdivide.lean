import PathDiscrepancy.Preferred
import PathDiscrepancy.Suppress

/-! Recover the original incidence columns on both versions of the drawing.
No integer abscissa is strictly between two consecutive integer layers. -/
namespace PathDiscrepancy.Grid
open Ordered Drawing Finset
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C : Finset R} {E : Finset Edge} {ψ : ℕ → R} {b : R}
variable {B : Site C → Prop} {p q : Site C} {O K : Finset (Site C)}

def sourceStep (O : Finset (Site C)) (E : Finset Edge) (ψ : ℕ → R) (b : R)
    (p q : Site C) := p ∈ O ∧ q ∈ O ∧ original E ψ b p q

def integral (O : Finset (Site C)) := ∀ p ∈ O, ∃ j : ℕ, p.1.val = (j:R)

theorem source_refines (E : Finset Edge) (ψ : ℕ → R) (b W : R)
    (cols : integral O) (keep : ∀ u ∈ O, B u) :
    Substitution (favored E ψ B b) (sourceStep O E ψ b) (tariff W) (tariff W) O := by
  refine ⟨fun _ _ h => ⟨h.1,h.2.1⟩,?_⟩
  intro p q h
  obtain ⟨op,oq,orig⟩ := h
  obtain ⟨e,he,be,hxy,mp,mq,px,qx⟩ := orig.span
  obtain ⟨r,hr,cr,all⟩ := itinerary ψ e B W hxy (mp ▸ keep p op) (mq ▸ keep q oq)
  have path : route (favored E ψ B b) p q r :=
    ⟨hr.1.trans (congrArg some mp.symm),hr.2.1.trans (congrArg some mq.symm),
      hr.2.2.imp (fun {_ _} h => ⟨e,he,be,h⟩)⟩
  refine ⟨r,path,?_,by rw [mp,mq]; exact cr⟩
  have ne : p ≠ q := fun eq => hxy.2.1.ne (congrArg (fun z : Site C => z.1.val) eq)
  have nd := increasing_nodup level r (path.2.2.imp (fun {_ _} edge => edge.lt))
  apply just_ends path nd op oq ne
  intro u hu ou
  obtain ⟨j,ej⟩ := cols u ou
  obtain ⟨mu,le,ge,_⟩ := all u hu
  have lo : e.1.1 ≤ j := (Nat.cast_le (α := R)).mp (by rw [← px,← ej]; exact le)
  have hi : j ≤ e.1.1 + 1 := (Nat.cast_le (α := R)).mp
    (by rw [Nat.cast_add,Nat.cast_one,← qx,← ej]; exact ge)
  rcases (show j = e.1.1 ∨ j = e.1.1+1 by omega) with i|i
  · left
    have eq : u.1 = p.1 := Subtype.ext (by rw [ej,i,px])
    exact mu.trans ((congrArg (mark ψ e) eq).trans mp.symm)
  · right
    have eq : u.1 = q.1 := Subtype.ext (by rw [ej,i,Nat.cast_add,Nat.cast_one,qx])
    exact mu.trans ((congrArg (mark ψ e) eq).trans mq.symm)

theorem rise_cost (W : R) {x y : Site C} {p : List (Site C)}
    (h : route (fun u v => level u < level v) x y p) :
    cost (tariff W) p = cost energy p + ((level y:R) - level x)*W := by
  induction p using List.twoStepInduction generalizing x with
  | nil => simp [route] at h
  | singleton z =>
    have e : z = x := Option.some.inj h.1
    have f : z = y := Option.some.inj h.2.1
    subst x y
    simp [cost]
  | cons_cons z u t _ ih =>
    have eq : z = x := Option.some.inj h.1
    subst x
    have lt : (level z:R) < level u := Nat.cast_lt.mpr (List.isChain_cons_cons.mp h.2.2).1
    have tail := ih u (tail_route h)
    change tariff W z u + cost (tariff W) (u::t) =
      energy z u + cost energy (u::t) + ((level y:R) - level z)*W
    rw [tariff,abs_of_pos (sub_pos.mpr lt),tail]
    ring

theorem source_rises {x y : Site C} (h : sourceStep O E ψ b x y) : level x < level y := by
  obtain ⟨_,_,_,span,_⟩ := h.2.2.span
  exact rank_strict x.1.property span.2.1

omit [IsStrictOrderedRing R] in
theorem favored_route {s t : Site C} {r : List (Site C)} (h : route (favored E ψ B b) s t r) :
    route (network E ψ B) s t r ∧ r.Nodup :=
  ⟨⟨h.1,h.2.1,h.2.2.imp (fun {_ _} e => .inl e.segment)⟩,
    increasing_nodup level r (h.2.2.imp (fun {_ _} e => e.lt))⟩

end PathDiscrepancy.Grid
