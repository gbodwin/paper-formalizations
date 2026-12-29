import PathDiscrepancy.Geodesic
import PathDiscrepancy.Refine

/-! The sentence following Definition 3.1. A closed walk is allowed to
have cost zero. Strict positivity is needed only after tie breaking. -/
namespace PathDiscrepancy.Ordered
variable {V R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
variable {a : V → V → Prop} {w : V → V → R} {s t : V} {p : List V}

def NoNegative (a : V → V → Prop) (w : V → V → R) :=
  ∀ x q, route a x x q → 0 ≤ cost w q

def StrictCycles (a : V → V → Prop) (w : V → V → R) :=
  ∀ x q, route a x x q → 1 < q.length → 0 < cost w q

theorem simplify_walk (nn : NoNegative a w) (hp : route a s t p) :
    ∃ q, route a s t q ∧ q.Nodup ∧ cost w q ≤ cost w p ∧
      (StrictCycles a w → cost w q = cost w p → q = p) := by
  classical
  induction p using List.twoStepInduction generalizing s with
  | nil => simp [route] at hp
  | singleton x => exact ⟨[x],hp,by simp,le_rfl,fun _ _ => rfl⟩
  | cons_cons x y b _ ih =>
    have e : x = s := Option.some.inj hp.1
    subst s
    obtain ⟨edge,chain⟩ := List.isChain_cons_cons.mp hp.2.2
    have tail : route a y t (y::b) := ⟨rfl,by simpa using hp.2.1,chain⟩
    obtain ⟨q,hq,nq,le,rigid⟩ := ih y tail
    obtain ⟨ys,rfl⟩ := List.head?_eq_some_iff.mp hq.1
    have walk := List.isChain_cons_cons.mpr (show a x y ∧ (y::ys).IsChain a from ⟨edge,hq.2.2⟩)
    have le' : cost w (x::y::ys) ≤ cost w (x::y::b) := add_le_add_right le _
    by_cases seen : x ∈ y::ys
    · obtain ⟨l,r,eq⟩ := List.append_of_mem seen
      have path : ((x::l) ++ x::r).IsChain a := by rw [List.cons_append,← eq]; exact walk
      have cycle : route a x x ((x::l) ++ [x]) :=
        ⟨rfl,List.getLast?_eq_some_iff.mpr ⟨x::l,rfl⟩,(List.isChain_split.mp path).1⟩
      have fin := hq.2.1
      rw [eq,List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at fin
      rw [eq] at nq le'
      rw [← List.cons_append,cost_join] at le'
      refine ⟨x::r,⟨rfl,fin,(List.isChain_split.mp path).2⟩,
        (List.nodup_append.mp nq).2.1,(le_add_of_nonneg_left (nn _ _ cycle)).trans le',?_⟩
      intro strict same
      have pos := strict _ _ cycle (by simp)
      exact ((lt_add_of_pos_left (cost w (x::r)) pos).not_ge (le'.trans_eq same.symm)).elim
    refine ⟨x::y::ys,⟨rfl,by simpa using hq.2.1,walk⟩,
      List.nodup_cons.mpr ⟨seen,nq⟩,le',?_⟩
    intro strict same
    exact congrArg (List.cons x) (rigid strict (add_left_cancel same))

end PathDiscrepancy.Ordered
