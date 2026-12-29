import Directed.Solver
import Directed.Dual

/-! The path packing LP and its exact relation to fractional cover. -/
namespace Directed
open Finset
variable {V K : Type} [DecidableEq V] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {R : Finset (Finset V)} {c w : V → K} {f : ↥R → K}

def incidence (R : Finset (Finset V)) (x : V) (S : ↥R) : K :=
  if x ∈ S.val then 1 else 0

def load (f : ↥R → K) (x : V) := ∑ S : ↥R, if x ∈ S.val then f S else 0

def Packs (c : V → K) (f : ↥R → K) := (∀ S, 0 ≤ f S) ∧ (∀ x, load f x ≤ c x)

instance [Fintype V] (c : V → K) (f : ↥R → K) : Decidable (Packs c f) := by
  unfold Packs
  infer_instance

omit [IsStrictOrderedRing K] in
theorem primal_iff : LP.Primal (incidence R) c f ↔ Packs c f := by
  simp [LP.Primal, Packs, incidence, load, ite_mul]

theorem load_le (hf : Packs c f) (S : ↥R) {x : V} (hx : x ∈ S.val) : f S ≤ c x := by
  have h := single_le_sum (s := (univ : Finset ↥R))
    (f := fun T => if x ∈ T.val then f T else 0)
    (fun T _ => by split; exact hf.1 T; exact le_rfl) (mem_univ S)
  simp only [hx, ↓reduceIte] at h
  exact h.trans (hf.2 x)

omit [IsStrictOrderedRing K] in
/-- An empty resource path makes the maximization unbounded. -/
theorem unbounded (hc : ∀ x, 0 ≤ c x) (he : ∅ ∈ R) (t : K) (ht : 0 ≤ t) :
    ∃ f : ↥R → K, Packs c f ∧ ∑ S, f S = t := by
  let E : ↥R := ⟨∅,he⟩
  let g : ↥R → K := fun S => if S = E then t else 0
  refine ⟨g, ⟨fun S => by unfold g; split; exact ht; exact le_rfl, ?_⟩, by simp [g]⟩
  intro x
  refine le_trans (le_of_eq ?_) (hc x)
  apply sum_eq_zero
  intro S _
  by_cases h : S = E
  · subst S
    simp [E]
  · simp [g,h]

variable [Fintype V]

omit [IsStrictOrderedRing K] in
theorem dual_iff : LP.Dual (incidence R) (fun _ => (1 : K)) w ↔
    (∀ x, 0 ≤ w x) ∧ Covers R w := by
  have h (S : ↥R) : ∑ x, incidence R x S * w x = ∑ x ∈ S.val, w x := by
    simp only [incidence, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
  simp only [LP.Dual,h,Covers,Subtype.forall]

theorem weak (hf : Packs c f) (hw : ∀ x, 0 ≤ w x) (h : Covers R w) :
    ∑ S, f S ≤ bill c w := by
  simpa only [bill,one_mul] using LP.weak (primal_iff.mpr hf) (dual_iff.mpr ⟨hw,h⟩)

/-- Equality certifies both optima without a positivity or uniqueness convention. -/
def Optimal (c w : V → K) (f : ↥R → K) :=
  Packs c f ∧ (∀ x, 0 ≤ w x) ∧ Covers R w ∧ ∑ S, f S = bill c w

instance (c w : V → K) (f : ↥R → K) : Decidable (Optimal c w f) := by
  unfold Optimal
  infer_instance

theorem Optimal.bounds (h : Optimal c w f) :
    (∀ g : ↥R → K, Packs c g → ∑ S, g S ≤ ∑ S, f S) ∧
    (∀ u : V → K, (∀ x, 0 ≤ u x) → Covers R u → bill c w ≤ bill c u) := by
  obtain ⟨hf,hw,hc,he⟩ := h
  exact ⟨fun g hg => (weak hg hw hc).trans_eq he.symm,
    fun u hu hu' => he.symm.trans_le (weak hf hu hu')⟩

theorem strong (hc : ∀ x, 0 ≤ c x) (he : ∅ ∉ R) :
    ∃ (f : ↥R → K) (w : V → K), Optimal c w f := by
  have hf : Packs c (fun _ : ↥R => (0 : K)) := by
    exact ⟨fun _ => le_rfl, fun x => by simpa [load] using hc x⟩
  have hw : Covers R (fun _ => (1 : K)) := by
    intro S hs
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr (show S ≠ ∅ by rintro rfl; exact he hs)
    exact single_le_sum (f := fun _ => (1 : K)) (fun _ _ => zero_le_one) hx
  obtain ⟨f,w,hx,hy,e⟩ := LP.strong (primal_iff.mpr hf)
    (dual_iff.mpr ⟨fun _ => zero_le_one,hw⟩)
  exact ⟨f,w,primal_iff.mp hx,(dual_iff.mp hy).1,(dual_iff.mp hy).2,by
    simpa only [bill,one_mul] using e⟩

theorem Optimal.zero_iff (h : Optimal c w f) (hc : ∀ x, 0 ≤ c x) :
    ∑ S, f S = 0 ↔ Hits R (univ.filter (fun x => c x = 0)) := by
  obtain ⟨hf,hw,hcov,he⟩ := h
  constructor
  · intro hz S hs
    have hb := (sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (hc x) (hw x)).mp
      (he.symm.trans hz)
    by_contra! bad
    have h0 : ∑ x ∈ S, w x = 0 := by
      apply sum_eq_zero
      intro x hx
      exact (mul_eq_zero.mp (hb x (mem_univ _))).resolve_left
        (fun e => bad x hx (mem_filter.mpr ⟨mem_univ _,e⟩))
    exact one_pos.not_ge (h0 ▸ hcov S hs)
  · intro hh
    apply sum_eq_zero
    intro S _
    obtain ⟨x,hx,hx'⟩ := hh S.val S.property
    exact le_antisymm ((load_le hf S hx).trans_eq (mem_filter.mp hx').2) (hf.1 S)

theorem Optimal.positive_iff (h : Optimal c w f) (hc : ∀ x, 0 < c x) :
    0 < ∑ S, f S ↔ R.Nonempty := by
  rw [lt_iff_le_and_ne, and_iff_right (sum_nonneg fun S _ => h.1.1 S), ne_comm,
    Ne, h.zero_iff (fun x => (hc x).le)]
  constructor
  · intro k
    by_contra hn
    exact k (fun S hs => (hn ⟨S, hs⟩).elim)
  · rintro ⟨S,hs⟩ hh
    obtain ⟨x,_,hx⟩ := hh _ hs
    exact (hc x).ne' (mem_filter.mp hx).2

end Directed
