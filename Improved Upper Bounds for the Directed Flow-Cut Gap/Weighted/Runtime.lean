import Weighted.Reference
namespace Directed.Weighted
open Finset

variable {I J Z X : Type} {C n N : ℕ}

def prepare [Fintype I] [Fintype J] [Fintype Z] (M : Index I J Z → Row I J Z) :=
  univ.map (⟨fun i => (i,M i),fun _ _ h => congrArg Prod.fst h⟩ :
    Index I J Z ↪ Index I J Z × Row I J Z)

theorem prepare_size [Fintype I] [Fintype J] [Fintype Z] (M : Index I J Z → Row I J Z) :
    let i := Fintype.card I
    let j := Fintype.card J
    let z := Fintype.card Z
    (prepare M).card = 2*i + j*(1+2*z+z*z) := by
  rw [prepare,card_map,card_univ]
  exact (dimensions I J Z).2

theorem prepare_faithful [Fintype I] [Fintype J] [Fintype Z] (M : Index I J Z → Row I J Z)
    {K : Type} [Field K] [LinearOrder K] (w : I → K) (d : J → Z → K) :
    Holds M w d ↔ ∀ r ∈ prepare M,
      r.2.1.get w d ≤ r.2.2.1.get w d + r.2.2.2.get w d := by
  constructor
  · intro h r hr
    obtain ⟨i,_,rfl⟩ := mem_map.mp hr
    exact h i
  intro h i
  exact h (i,M i) (mem_map.mpr ⟨i,mem_univ _,rfl⟩)

theorem fee_mono (h : n ≤ N) (C : ℕ) : Ram.ceiling n C ≤ Ram.ceiling N C := by
  rw [Ram.expanded, Ram.expanded]
  unfold Ram.base Ram.slope
  gcongr

theorem tape_mono (h : n ≤ N) (C : ℕ) : Serial.tapeBound n C ≤ Serial.tapeBound N C := by
  unfold Serial.tapeBound
  gcongr

theorem Good.resources {p : Plan X} {u v : X → Prop} (h : Good C n (bound n) p u v)
    (hn : 6 ≤ n) :
    p.order ≤ n^9 ∧ p.bits C ≤ Serial.tapeBound (n^9) C ∧
    ∀ t, t.length = p.bits C →
      (p.run t).2 ≤ Ram.base (n^9)+(C+1)*Ram.slope (n^9) := by
  have g := h.room.trans (polynomial_order n hn)
  exact ⟨g,h.size.trans (tape_mono g C),fun t l =>
    (h.fee t l).trans ((fee_mono g C).trans_eq (Ram.expanded _ _))⟩

theorem model_size {V E : Type} [Fintype V] [Fintype E]
    (D : Finset (V × V)) (M : Index E ↥D (V ⊕ E) → Row E ↥D (V ⊕ E)) :
    let v := Fintype.card V
    let e := Fintype.card E
    let z := v + e
    Fintype.card (Column E ↥D (V ⊕ E)) ≤ e+v*v*z ∧
    (prepare M).card ≤ 2*e+v*v*(1+2*z+z*z) := by
  intro v e z
  have h : Fintype.card ↥D ≤ v*v := by
    rw [Fintype.card_coe]; exact (card_le_univ _).trans_eq (Fintype.card_prod V V)
  have s : Fintype.card (V ⊕ E) = z := Fintype.card_sum
  rw [(dimensions E ↥D (V ⊕ E)).1,prepare_size,s]
  constructor <;> gcongr
end Directed.Weighted
