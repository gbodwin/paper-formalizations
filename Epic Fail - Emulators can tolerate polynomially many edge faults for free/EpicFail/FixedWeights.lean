import EpicFail.WeightChoice

/-! The edge-failure argument in Appendix B.1. The edge set of the
emulator stays in place, including edges also named by the fault set.
Separate fixed weights on the entire emulator from one fixed shortcut. -/
noncomputable section
open scoped ENNReal
namespace EpicFail.FixedWeights

variable {V : Type*} [DecidableEq V] {E F G H : Edges V} {w a : Weight V}
  {f t : ℕ} {x y : V}

/-- All emulator weights are chosen once, before the faults. -/
def Static (E H : Edges V) (w a : Weight V) (f t : ℕ) :=
  ∀ F, Valid E f F → Approximates (E \ F) H w a t

/-- Noncontraction alone forces both the shortcut weight, if present,
and the distance via all possible alternative routes to be infinite. -/
theorem forced (cut : dist (E \ F) w x y = ∞)
    (lower : dist (E \ F) w x y ≤ dist H a x y) :
    dist H a x y = ∞ ∧ (s(x,y) ∈ H → a s(x,y) = ∞) := by
  rw [cut] at lower
  exact ⟨top_unique lower,fun h => top_unique (lower.trans (direct h))⟩

/-- If the same weighted emulator is used after two fault sets, compare
its lower bound for the first set with its upper bound for the second. -/
theorem compare (h : Static E H w a f t) (hf : Valid E f F) (hg : Valid E f G) (x y : V) :
    dist (E \ F) w x y ≤ t * dist (E \ G) w x y :=
  (h F hf x y).1.trans (h G hg x y).2

theorem incompatible (hf : Valid E f F) (hg : Valid E f G)
    (cut : dist (E \ F) w x y = ∞) (finite : dist (E \ G) w x y ≠ ∞) :
    ¬ Static E H w a f t := by
  intro h
  have le := compare h hf hg x y
  rw [cut] at le
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top t) finite (top_unique le)

/-- The empty-fault obstruction holds for every fixed topology, even
without a direct shortcut between the separated endpoints. -/
theorem impossible (hf : Valid E f F) (cut : dist (E \ F) w x y = ∞)
    (before : dist E w x y ≠ ∞) (t : ℕ) :
    ¬ ∃ H a, Static E H w a f t := by
  rintro ⟨H,a,h⟩
  exact incompatible hf (G := ∅) ⟨Finset.empty_subset _,by simp⟩ cut (by simpa using before) h

/-- Exact feasibility without a size constraint. In the reverse direction
use the original edges with fixed weights scaled by the stretch. -/
theorem criterion (E : Edges V) (w : Weight V) (f : ℕ) (ht : 0 < t) :
    (∃ H a, Static E H w a f t) ↔
    ∀ F, Valid E f F → ∀ x y, dist (E \ F) w x y ≤ t * dist E w x y := by
  constructor
  · rintro ⟨H,a,h⟩ F hf x y
    simpa using compare h hf (G := ∅) ⟨Finset.empty_subset _,by simp⟩ x y
  · intro h
    let b : Weight V := fun e => t * w e
    refine ⟨E,b,?_⟩
    intro F hf x y
    refine ⟨compare_cost ?_,stretch ht ?_⟩
    · intro u v he
      exact (h F hf u v).trans (mul_le_mul_right (direct he) _)
    · intro u v he
      exact direct (w := b) (Finset.mem_sdiff.mp he).1

open WeightChoice

/-- Keep just the extra shortcut 02 at infinity. Use the ordinary
post-fault distance update on the two edges of the underlying path. -/
def hybrid (F : Edges U) : Weight U := fun e =>
  if e = s(0,2) then ∞ else update (path \ F) Short.unit e

theorem hybrid_exact (F : Edges U) :
    hybrid F s(0,2) = ∞ ∧ Approximates (path \ F) graph Short.unit (hybrid F) 1 := by
  refine ⟨by simp [hybrid],fun u v => ⟨compare_cost ?_,?_⟩⟩
  · intro x y _
    unfold hybrid
    split
    · exact le_top
    · exact le_refl _
  · rw [Nat.cast_one,one_mul]
    apply compare_cost
    intro x y he
    have hp := (Finset.mem_sdiff.mp he).1
    have diff : s(x,y) ≠ s(0,2) := by
      intro eq
      exact (by decide : s(0,2) ∉ path) (eq ▸ hp)
    have le := direct (w := hybrid F) (Finset.mem_insert_of_mem hp : s(x,y) ∈ graph)
    simp only [hybrid,diff,↓reduceIte,update_pair] at le
    exact le.trans (direct he)

/-- Both readings on one instance. The input is the unit path 0–1–2.
One fault disconnects 0 and 2. A single fixed, unused shortcut poses no
obstruction if the other weights can change. -/
theorem separation :
    let F : Edges U := {s(0,1)}
    Valid path 1 F ∧ s(0,2) ∈ graph ∧ dist path Short.unit 0 2 = 2 ∧
    dist (path \ F) Short.unit 0 2 = ∞ ∧
    (∀ t : ℕ, ¬ ∃ H a, Static path H Short.unit a 1 t) ∧
    (∀ G, Valid path 1 G → hybrid G s(0,2) = ∞ ∧
      Approximates (path \ G) graph Short.unit (hybrid G) 1) := by
  let F : Edges U := {s(0,1)}
  have valid : Valid path 1 F := ⟨by decide,by decide⟩
  have before : dist path Short.unit 0 2 = 2 := by
    apply le_antisymm _ (Short.two (by decide) (by decide))
    have l : dist path Short.unit 0 1 ≤ 1 := direct (by decide)
    have r : dist path Short.unit 1 2 ≤ 1 := direct (by decide)
    exact (triangle path Short.unit 0 1 2).trans ((add_le_add l r).trans (by norm_num))
  have cut : dist (path \ F) Short.unit 0 2 = ∞ := by
    apply cut_top (· = 0) rfl (by decide)
    intro a b ha _ he
    subst a
    exact ((by decide : ∀ b : U, s(0,b) ∉ path \ F) b he).elim
  exact ⟨valid,by decide,before,cut,impossible valid cut (by rw [before]; norm_num),
    fun G _ => hybrid_exact G⟩

end EpicFail.FixedWeights
