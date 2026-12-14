import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-! A cut certificate for simultaneous incidence quotas. A vertex token
can consume an incidence or use one of the spare places. Consuming an
incidence displaces its token to a slot on the corresponding path. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Sluice
open Finset
variable {V I E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq I]
  (v : E → V) (i : E → I) {b a H s : ℕ}

def across (T : Finset V) (R : Finset I) : Finset E :=
  univ.filter fun e => v e ∈ T ∧ i e ∉ R

def Cuts (b a H : ℕ) : Prop :=
  ∀ (T : Finset V) (R : Finset I), H + T.card*b ≤ Fintype.card V*b + R.card*a + (across v i T R).card

def allowed : (V × Fin b ⊕ E) → (E ⊕ Fin s ⊕ I × Fin a) → Prop
  | .inl x, .inl e => v e = x.1
  | .inl _, .inr (.inl _) => True
  | .inr e, .inl d => e = d
  | .inr e, .inr (.inr y) => i e = y.1
  | _, _ => False

variable [Fintype I]
noncomputable def options (x : V × Fin b ⊕ E) : Finset (E ⊕ Fin s ⊕ I × Fin a) :=
  open Classical in univ.filter (allowed v i x)

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem option {x : V × Fin b ⊕ E} {y : E ⊕ Fin s ⊕ I × Fin a} :
    y ∈ options v i x ↔ allowed v i x y := by
  classical
  simp [options]

theorem hall [DecidableEq E] (cuts : Cuts v i b a H) (slack : s = Fintype.card V*b-H)
    (Z : Finset (V × Fin b ⊕ E)) :
    Z.card ≤ (Z.biUnion (options (a := a) (s := s) v i)).card := by
  classical
  let A := Z.toRight
  let T := Z.toLeft.image Prod.fst
  let R := A.image i
  let C := across v i T R
  let N := Z.biUnion (options (a := a) (s := s) v i)
  have self (e) (m : e ∈ A) : Sum.inl e ∈ N :=
    mem_biUnion.mpr ⟨.inr e,mem_toRight.mp m,(option ..).mpr (show e = e from rfl)⟩
  have size : Z.toLeft.card + A.card = Z.card := card_toLeft_add_card_toRight
  rcases Z.toLeft.eq_empty_or_nonempty with zero|some
  · have le : A.card ≤ N.card := card_le_card_of_injOn Sum.inl self
      (fun _ _ _ _ eq => Sum.inl.inj eq)
    rw [zero,card_empty,zero_add] at size
    exact size ▸ le
  let Y := (A ∪ C).disjSum ((univ : Finset (Fin s)).disjSum (R ×ˢ (univ : Finset (Fin a))))
  have contained : Y ⊆ N := by
    rintro (e|t|y) m
    · rcases mem_union.mp (inl_mem_disjSum.mp m) with own|cross
      · exact self e own
      obtain ⟨x,mx,eq⟩ := mem_image.mp (mem_filter.mp cross).2.1
      exact mem_biUnion.mpr ⟨.inl x,mem_toLeft.mp mx,(option ..).mpr eq.symm⟩
    · obtain ⟨x,mx⟩ := some
      exact mem_biUnion.mpr ⟨.inl x,mem_toLeft.mp mx,(option ..).mpr trivial⟩
    obtain ⟨e,me,eq⟩ := mem_image.mp (mem_product.mp
      (inr_mem_disjSum.mp (inr_mem_disjSum.mp m))).1
    exact mem_biUnion.mpr ⟨.inr e,mem_toRight.mp me,(option ..).mpr eq⟩
  have separate : Disjoint A C := disjoint_left.mpr fun e w m =>
    (mem_filter.mp m).2.2 (mem_image_of_mem i w)
  have count : Y.card = A.card + C.card + (s + R.card*a) := by
    simp only [Y,card_disjSum,card_union_of_disjoint separate,card_product,card_univ,Fintype.card_fin]
  have bound : Z.toLeft.card ≤ T.card*b := by
    have sub : Z.toLeft ⊆ T ×ˢ (univ : Finset (Fin b)) :=
      fun x m => mem_product.mpr ⟨mem_image_of_mem _ m,mem_univ _⟩
    simpa using card_le_card sub
  refine le_trans ?_ (card_le_card contained)
  have pay : H + T.card*b ≤ Fintype.card V*b + R.card*a + C.card := cuts T R
  omega

end OnlineReachabilityPreservers.Sluice
