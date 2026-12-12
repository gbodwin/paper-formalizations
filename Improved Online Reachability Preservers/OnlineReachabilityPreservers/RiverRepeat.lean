import OnlineReachabilityPreservers.RiverBypass
import OnlineReachabilityPreservers.MixedBlockMass

/-! Any bridge created by marked contiguous splitting would need
both a crossing return and a river with no available bypass. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.River
open Finset MixedBlock
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}

def Crossing (rows : Fin p → List (Fin n)) (W : ℕ) (i : Fin p) (x : Fin n) : Prop :=
  ∃ y B C D, EightReturn rows i x y B C D ∧ (rows i).idxOf y/W < (rows i).idxOf x/W

def Reserve (rows : Fin p → List (Fin n)) (W : ℕ) (T : Fin p → Finset (Fin n)) : Prop :=
  ∀ i, ∀ x ∈ T i, ∀ P, (T P).Nonempty → P ≠ i →
    ∃ y B C D, EightReturn rows i x y B C D ∧ (rows i).idxOf y/W < (rows i).idxOf x/W ∧
      B ≠ P ∧ C ≠ P ∧ D ≠ P

theorem crossing_repeat {R s t} (w : OtherRowWalk rows R s t 7)
    (minimal : ∀ {l}, OtherRowWalk rows R s t l → 7 ≤ l)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j →
      y ∈ rows i → y ∈ rows j → x = y)
    (safe : NoDirectedComparisonTriangle rows)
    {a : ℕ} (ha : a ≤ 2) (eq : w.row a = w.row (a+4))
    {i j : ListBlockIndex rows W} (ne : i ≠ j)
    (first : i.fst = w.row a) (last : j.fst = w.row (a+4))
    (x : w.vertex (a+1) ∈ marked rows W T i) (y : w.vertex (a+4) ∈ marked rows W T j) :
    Crossing rows W i.fst (w.vertex (a+1)) := by
  have same := first.trans (eq.trans last.symm)
  have away (q : ℕ) (lo : a < q) (hi : q < a+4) : i.fst ≠ w.row q := by
    rw [first]
    intro e
    have := triangle_free_repeat_gap (@unique) safe w (fun z => minimal z) lo (by omega) e
    omega
  obtain ⟨_,hx,_⟩ := mem_marked.mp x
  obtain ⟨on,hy,_⟩ := mem_marked.mp y
  rw [← same] at on
  have hy : (rows i.fst).idxOf (w.vertex (a+4)) / W = j.snd.val := by rw [same]; exact hy
  refine ⟨w.vertex (a+4),w.row (a+1),w.row (a+2),w.row (a+3),
    ⟨on,away _ (by omega) (by omega),away _ (by omega) (by omega),away _ (by omega) (by omega),
    w.vertex (a+2),w.vertex (a+3),(w.step (a+1) (by omega)).2,
    (w.step (a+2) (by omega)).2,(w.step (a+3) (by omega)).2⟩,?_⟩
  have back := (shortest_otherRowWalk w (fun z => minimal z)).2 a (a+4) (by omega) (by omega) eq
  have left := (w.step a (by omega)).2
  have right := (w.step (a+4) (by omega)).2
  rw [← eq,← first] at right back
  rw [← first] at left
  have le := Nat.div_le_div_right (c := W) (right.2.2.trans (back.2.2.trans left.2.2)).le
  apply lt_of_le_of_ne le
  intro e
  apply ne
  have val := hx.symm.trans (e.symm.trans hy)
  rcases i with ⟨i,u⟩
  rcases j with ⟨j,v⟩
  change i = j at same
  subst j
  exact congrArg (fun k => (⟨i,k⟩ : ListBlockIndex rows W)) (Fin.ext val)

end OnlineReachabilityPreservers.River
