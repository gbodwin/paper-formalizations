import Spanning.LevelPair
import Spanning.ShuffleBatch

namespace Spanning.Levels
open Shuffle Finset
variable {K A B J : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Fintype B] [DecidableEq B] [Fintype J] [DecidableEq J]

/-- A deterministic transformation can decline a ticket. For each
accepted outcome the number of preimages is bounded by the mass in
the target law times the size of the entire ticket space. -/
def Dominated (E : Finset A) (f : A → Option B) (μ : Law K B) :=
  ∀ y, ((E.filter fun x => f x = some y).card:K) ≤ E.card*μ.mass y

theorem uniform_dom {E : Finset A} {F : Finset B} {f : A → B} {c : ℕ}
    (h : EvenMap E F f c) (live : F.Nonempty) :
    Dominated E (fun x => some (f x)) (Law.uniform K F live) := by
  intro y
  by_cases hy : y ∈ F
  · have p : (0:K) < F.card := by exact_mod_cast card_pos.mpr live
    simp only [Option.some.injEq,h.fibers y hy,h.count,Law.uniform,hy,ite_true,Nat.cast_mul]
    rw [mul_comm (F.card:K),mul_assoc,mul_inv_cancel₀ p.ne',mul_one]
  · have empty : (E.filter fun x => some (f x) = some y) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨a,b⟩ := mem_filter.mp hx
      exact hy (Option.some.inj b ▸ h.safe x a)
    rw [empty,card_empty,Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) ((Law.uniform K F live).positive y)

def chooseAll (z : J → Option B) : Option (J → B) :=
  if h : ∀ i, (z i).isSome = true then some fun i => (z i).get (h i) else none

omit [Fintype B] [DecidableEq B] [DecidableEq J] in
theorem chooseAll_iff (z : J → Option B) (y : J → B) :
    chooseAll z = some y ↔ ∀ i, z i = some (y i) := by
  rw [chooseAll]
  split
  · rename_i h
    rw [Option.some.injEq,funext_iff]
    apply forall_congr'
    intro i
    rw [← Option.some.injEq,Option.some_get]
  · rename_i h
    exact ⟨fun no => by contradiction,fun all => False.elim
      (h (fun i => by rw [all i]; rfl))⟩

theorem dom_pi {E : J → Finset A} {f : J → A → Option B} {μ : J → Law K B}
    (h : ∀ j, Dominated (E j) (f j) (μ j)) :
    Dominated (Fintype.piFinset E) (fun x => chooseAll fun i => f i (x i)) (Law.independent μ) := by
  intro y
  let X := fun i => (E i).filter fun x => f i x = some (y i)
  have e : ((Fintype.piFinset E).filter fun x =>
      chooseAll (fun i => f i (x i)) = some y) = Fintype.piFinset X := by
    ext x
    simp only [mem_filter,Fintype.mem_piFinset,X,chooseAll_iff,forall_and]
  rw [e,Fintype.card_piFinset,Fintype.card_piFinset,Nat.cast_prod,Nat.cast_prod]
  simp only [Law.independent,← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => h i (y i))

end Spanning.Levels
