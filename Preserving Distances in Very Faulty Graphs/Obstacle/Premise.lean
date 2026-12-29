import Obstacle.Size
import Obstacle.Ownership
namespace VeryFaulty.Unit.AB
open Finset Sum Tracks Matching
set_option exponentiation.threshold 5000

theorem liftPrune {V B R : Type} [DecidableEq B] {f : V → B} (hf : Function.Injective f)
    (G : Edges V) (O : R → Edges V) :
    (fun z => lift f (pruning G O z)) = pruning (lift f G) (fun r => lift f (O r)) := by
  classical
  funext z
  apply Finset.ext
  intro p
  simp only [lift,pruning,mem_image,mem_filter]
  constructor
  · rintro ⟨q,⟨a,b⟩,rfl⟩
    refine ⟨⟨q,a,rfl⟩,?_⟩
    rintro r ⟨w,c,e⟩
    exact b r (map_inj hf e ▸ c)
  · rintro ⟨⟨q,a,rfl⟩,b⟩
    exact ⟨q,⟨a,fun r c => b r ⟨q,c,rfl⟩⟩,rfl⟩

theorem liftDisjoint {V B : Type} [DecidableEq B] {f : V → B} (hf : Function.Injective f)
    {G H : Edges V} (d : Disjoint G H) : Disjoint (lift f G) (lift f H) := by
  apply disjoint_left.mpr
  intro p e r
  obtain ⟨q,a,rfl⟩ := mem_image.mp e
  obtain ⟨w,b,h⟩ := mem_image.mp r
  exact disjoint_left.mp d a (map_inj hf h ▸ b)

variable {h : ℕ}
abbrev PadV (h : ℕ) := CoreV h ⊕ Fin (h^1902 - Fintype.card (CoreV h))
abbrev Sources (h : ℕ) := Starts h × Starts h
abbrev Targets (h : ℕ) := Copies h × Points h × Points h
abbrev Demands (h : ℕ) := RouteId (Starts h) (Dirs h) (Copies h)

theorem flatSet (hh : 2^60 ≤ h) : ∃ f : Dirs h ↪ Starts h, ∀ a b, norm (f a) = norm (f b) := by
  apply sphere
  simp only [Dirs,Fintype.card_fin]
  have hn : 1 < h := by omega
  calc
    _ ≤ (26*(h^19)^2)*h^365 := by
      have : 0 < (h^19)^2 := by positivity
      exact Nat.mul_le_mul_right _ (by omega)
    _ = 26*h^403 := by ring
    _ ≤ h*h^403 := Nat.mul_le_mul_right _ (by omega)
    _ = h^404 := by ring
    _ < h^475 := Nat.pow_lt_pow_right hn (by decide)
    _ = _ := by ring

open scoped Classical in
/-- The fixed-loss B.8 premise. Terminal and demand counts are given by rates.
Every bit pattern is realized by literal edge-set removal from one graph. -/
theorem premise (hh : 2^60 ≤ h) :
    Fintype.card (PadV h) = h^1902 ∧
    ∃ (G : Edges (PadV h)) (O : Demands h → Edges (PadV h))
      (X : Sources h → PadV h) (Y : Targets h → PadV h) (y : Demands h → Targets h),
      Function.Injective X ∧ Function.Injective Y ∧ (∀ i j, X i ≠ Y j) ∧
      Function.Injective (fun r => (x r,y r)) ∧
      (∀ r, O r ⊆ G) ∧ (∀ r w, r ≠ w → Disjoint (O r) (O w)) ∧
      Code (pruning G O) X Y x y (dist h) h := by
  let _ : DecidableEq (CoreV h) := Classical.typeDecidableEq _
  have hp : 0 < h := by omega
  obtain ⟨f,hf⟩ := flatSet hh
  let T := layered f hf h
  let o : Copies h := ⟨0,by positivity⟩
  let i := (inl : CoreV h → PadV h)
  have hi : Function.Injective i := inl_injective
  refine ⟨?_,lift i (core T o (fun _ => true)),fun r => lift i (owned T o r),
    fun s => i (left T o s),fun t => i (right t),y T,?_,?_,?_,distinct T hp o,
    fun _ => image_mono _ (filter_subset _ _),fun r w ne => liftDisjoint hi (disjoint T o ne),?_⟩
  · unfold PadV
    rw [Fintype.card_sum,Fintype.card_fin,Nat.add_sub_of_le (room hh)]
  · intro u v e
    have eq := (Prod.mk.inj (inl.inj (Prod.mk.inj (inl.inj (hi e))).1)).2
    exact Prod.ext (start_inj h (Prod.mk.inj (Prod.mk.inj eq).2).1)
      (start_inj h (Prod.mk.inj (Prod.mk.inj eq).2).2)
  · rintro ⟨c,p,q⟩ ⟨b,s,t⟩ e
    have eq := Prod.mk.inj (inl.inj (Prod.mk.inj (inl.inj (hi e))).1)
    exact Prod.ext eq.1 (Prod.mk.inj eq.2).2
  · intro s t e
    exact Bool.false_ne_true (Prod.mk.inj (Prod.mk.inj (inl.inj (hi e))).2).1
  rw [← liftPrune hi]
  exact pad (Fin (h^1902 - Fintype.card (CoreV h))) (repaired T o hp)
end VeryFaulty.Unit.AB
