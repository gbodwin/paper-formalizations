import Affine
set_option autoImplicit false
namespace Bridge.Clean.LP
open Std Lean.Grind
open OrderedRing
open scoped Classical
variable {R X : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    {a b B : R} {xs : List X} {x : X}
attribute [local instance] Semiring.natCast Ring.intCast

variable {u : Env X R} {f g : Form X R} {c l v h : R}
theorem rising (e : ∀ z, f (put x u z)=z*c+a) (p : 0≤c) (b : l≤h) :
    f (put x u l)≤f (put x u h) := by
  have := mul_le_mul_of_nonneg_right b p
  grind

theorem falling (e : ∀ z, f (put x u z)=z*c+a) (p : c≤0) (b : l≤h) :
    f (put x u h)≤f (put x u l) := by
  have := mul_le_mul_of_nonpos_right b p
  grind

theorem root (lin : Linear (x::xs) f) :
    ∃ g : Form X R, Linear xs g ∧ ∀ u l v h, l≤v → v≤h → 0≤f (put x u v) →
      ∃ i j, (i=l ∨ i=g u) ∧ (j=h ∨ j=g u) ∧ l≤i ∧ i≤v ∧ v≤j ∧ j≤h ∧
        ∀ z, i≤z → z≤j → 0≤f (put x u z) := by
  obtain ⟨c,r,p,a,e⟩ := split lin
  by_cases zero : c=0
  · exact ⟨_,.fixed Q.zero,by intros; refine ⟨_,_,.inl rfl,.inl rfl,?_⟩;grind⟩
  let g := fun u => r u * (-c⁻¹)
  refine ⟨g,.mul (p.inv zero).neg a,?_⟩
  intro u l v h lo hi ok
  have eq : f (put x u (g u))=0 := by rw [e];unfold g;grind
  rcases LinearOrder.trichotomy 0 c with pos|z|neg
  · have m := fun {l h} (b : l≤h) => rising (e u) (Preorder.le_of_lt pos) b
    have rv : g u≤v := by
      apply Classical.byContradiction;intro bad
      have := mul_lt_mul_of_pos_right (show v<g u by grind) pos
      grind
    by_cases b : l≤g u
    · exact ⟨_,_,.inr rfl,.inl rfl,b,rv,hi,by grind,fun z s _ => by have := m s;grind⟩
    exact ⟨_,_,.inl rfl,.inl rfl,by grind,lo,hi,by grind,
      fun z s _ => by have := m (show g u≤z by grind);grind⟩
  · exact False.elim (zero z.symm)
  have m := fun {l h} (b : l≤h) => falling (e u) (Preorder.le_of_lt neg) b
  have rv : v≤g u := by
    apply Classical.byContradiction;intro bad
    have := mul_lt_mul_of_neg_right (show g u<v by grind) neg
    grind
  by_cases b : g u≤h
  · exact ⟨_,_,.inl rfl,.inr rfl,by grind,lo,rv,b,fun z _ s => by have := m s;grind⟩
  exact ⟨_,_,.inl rfl,.inl rfl,by grind,lo,hi,by grind,
    fun z _ s => by have := m (show z≤g u by grind);grind⟩
end Bridge.Clean.LP
