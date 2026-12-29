import Directed.MakeFast
import Directed.MakeDemand
namespace Directed.Maker
open Finset Adaptive
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
    {P : Finset (Pair V)} {U : Finset V} {B : ℚ}

abbrev Family (V : Type) := Pair V → V → ℚ
noncomputable def real (w : Family V) (j : Pair V) := lift (w j)
def weight (P : Finset (Pair V)) (U : Finset V) (w : Family V) :=
  ∑ j ∈ P, ∑ x ∈ U, w j x

omit [Fintype V] [LinearOrder V] in
theorem weight_cast (P : Finset (Pair V)) (U : Finset V) (w : Family V) :
    (weight P U w : ℝ) = W P U (real w) := by
  simp only [W,weight,Fair.cast_sum,real,lift]

def next (G : V → V → Prop) [DecidableRel G] (U : Finset V) (B : ℚ) (w : Family V) : Family V :=
  fun j => quick G U B (w j) j.1 j.2

variable {w : Family V} {ρ : ℝ} {cmp : ℚ → ℚ → Bool}
theorem minimal (v : OK G P U (real w) B) (hb : (0:ℝ) ≤ B) :
    Adaptive.Min G P U B (real (next G U B w)) := by
  have e (j : ↥P) := quick_spec (G:=G) (a:=j.val.1) (b:=j.val.2) (u:=w j.val)
    (v.nn j) (v.cap j) (v.far j) hb
  refine ⟨⟨fun j => (e j).1,fun j => (e j).2.1,fun j => (e j).2.2.1⟩,
    fun j hj => (e ⟨j,hj⟩).2.2.2.1,?_⟩
  intro t ht
  rw [W_eq,W_eq]
  exact sum_le_sum fun j _ => (e j).2.2.2.2 _ (ht.nn j) (ht.cap j) (ht.far j)

def compareQ (r a b : ℚ) := decide (r*b<a)
def Test (cmp : ℚ → ℚ → Bool) (ρ : ℝ) :=
  ∀ a b : ℚ, 0 ≤ a → 0 ≤ b → (cmp a b = true ↔ ρ*(b:ℝ) < a)
theorem compareQ_spec (r : ℚ) : Test (compareQ r) r := by
  intro a b _ _
  simp only [compareQ,decide_eq_true_eq,← Rat.cast_mul,Rat.cast_lt]

def update (G : V → V → Prop) [DecidableRel G] (cmp : ℚ → ℚ → Bool) (P : Finset (Pair V))
    (U : Finset V) (w : Family V) (B : ℚ) :=
  let z := next G U B w
  if cmp (weight P U w) (weight P U z) then (z,4*B) else (w,B)

theorem update_spec (test : Test cmp ρ) (v : OK G P U (real w) B) (hb : (0:ℝ) ≤ B) :
    let e := update G cmp P U w B
    Update G ρ P U (real w) B (real e.1) e.2 := by
  have m := minimal v hb
  have h : 0 ≤ weight P U w := (Rat.cast_nonneg (K:=ℝ)).mp (by rw [weight_cast]; exact W_nn v)
  have t : 0 ≤ weight P U (next G U B w) :=
    (Rat.cast_nonneg (K:=ℝ)).mp (by rw [weight_cast]; exact W_nn m.valid)
  have e := test _ _ h t
  rw [weight_cast,weight_cast] at e
  simp only [update,e]
  split
  · simp only [Rat.cast_mul,Rat.cast_ofNat]
    exact .adopt m (by assumption)
  · exact .stay m (le_of_not_gt (by assumption))
end Directed.Maker
