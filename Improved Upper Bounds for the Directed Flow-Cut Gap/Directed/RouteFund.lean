import Directed.TieEpoch
namespace Directed.Routes
open Finset Potential
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
    {U : Finset V} {a b : V} {B : ℚ} {f : V × V → ℚ} {R : ℚ} {x : V → ℚ}

def flux (f : V × V → ℚ) (g : V × V → ℚ) := ∑ e, f e*g e
def delta (d : V → ℚ) (e : V × V) := d e.2 - d e.1
def toll (x : V → ℚ) (e : V × V) := x e.1

structure Fund (G : V → V → Prop) (U : Finset V) (a b : V) (f : V × V → ℚ) (R : ℚ) : Prop where
  nn : ∀ e, 0 ≤ f e
  arc : ∀ i j, 0 < f (i,j) → i ∈ U ∧ G i j
  pay : ∀ d : V → ℚ, (∀ i, 0 ≤ d i) → (∀ i, d i ≤ 1) →
    (∀ i, i=a ∨ G a i → d i = 0) → d b = 1 → R ≤ flux f (delta d)

def support (G : V → V → Prop) (a : V) (f : V × V → ℚ) (i j : V) :=
  (i = a ∧ G i j) ∨ (i ≠ a ∧ 0 < f (i,j))
instance decSupport : DecidableRel (support G a f) := by unfold support; infer_instance

theorem connects (h : Fund G U a b f R) (r : 0 < R) :
    Can (support G a f) (univ.erase a) a b := by
  let H := support G a f
  suffices q : Can H univ a b from q.trim.mono (erase_subset ..)
  by_contra no
  let d (j : V) : ℚ := if Can H univ a j then 0 else 1
  have z : d a = 0 := ite_eq_left (.refl a)
  have y (j) (e : G a j) : d j = 0 := ite_eq_left (.edge (.inl ⟨rfl,e⟩))
  have p := h.pay d (by intro i; unfold d; split <;> norm_num)
    (by intro i; unfold d; split <;> norm_num)
    (fun i t => t.elim (by rintro rfl; exact z) (y i)) (ite_eq_right no)
  apply (r.trans_le p).not_ge
  apply sum_nonpos
  rintro ⟨i,j⟩ _
  rcases (h.nn (i,j)).eq_or_lt with t|t
  · rw [← t,zero_mul]
  apply mul_nonpos_of_nonneg_of_nonpos t.le
  apply sub_nonpos.mpr
  change d j ≤ d i
  have e : H i j := by
    by_cases m : i = a
    · exact .inl ⟨m,(h.arc i j t).2⟩
    exact .inr ⟨m,t⟩
  unfold d
  split_ifs with m n n <;> try norm_num
  exact m (n.join (mem_univ i) (.edge e))
end Directed.Routes
