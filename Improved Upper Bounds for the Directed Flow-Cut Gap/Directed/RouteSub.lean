import Directed.RouteTrim
namespace Directed.Routes
open Finset Potential
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
    {U : Finset V} {a b : V} {B : ℚ} {f : V × V → ℚ} {R : ℚ} {x : V → ℚ}

def debit (f : V × V → ℚ) (S : Finset (V × V)) (t : ℚ) (e : V × V) :=
  f e - if e ∈ S then t else 0

theorem linear (S : Finset (V × V)) (t : ℚ) (g : V × V → ℚ) :
    flux (debit f S t) g = flux f g - t * ∑ e ∈ S, g e := by
  simp [flux,debit,sub_mul,sum_sub_distrib,ite_mul,mul_sum,sum_ite_mem]

def cut (f : V × V → ℚ) (S : Finset (V × V)) (R : ℚ) :=
  (insert R (S.image f)).min' (insert_nonempty ..)

def arcs (f : V × V → ℚ) := univ.filter fun e => 0 < f e

omit [DecidableRel G] in
theorem reduce (h : Fund G U a b f R) (r : 0 < R)
    {l : List V} (nd : l.Nodup) (pos : ∀ e ∈ links b l, 0 < f e)
    (src : l.headD b = a ∨ G a (l.headD b)) :
    let S := links b l
    let t := cut f S R
    let g := debit f S t
    0 < t ∧ Fund G U a b g (R-t) ∧ (R=t ∨ (arcs g).card < (arcs f).card) := by
  intro S t g
  have hit : t ∈ insert R (S.image f) := min'_mem _ _
  have small (e) (m : e ∈ S) : t ≤ f e :=
    min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ m))
  have z : 0 < t := by
    rcases mem_insert.mp hit with eq|q
    · exact r.trans_eq eq.symm
    obtain ⟨e,m,eq⟩ := mem_image.mp q
    exact (pos e m).trans_eq eq
  have le (e) : g e ≤ f e := sub_le_self _ (by split; exact z.le; exact le_rfl)
  have nn (e) : 0 ≤ g e := by
    apply sub_nonneg.mpr
    split
    · exact small e (by assumption)
    exact h.nn e
  refine ⟨z,⟨nn,fun i j m => h.arc i j (m.trans_le (le _)),?_⟩,?_⟩
  · intro d n u s e
    rw [show g = debit f (links b l) t from rfl,linear,(total nd d d).2,e,s _ src,
      sub_zero,mul_one]
    linarith [h.pay d n u s e]
  rcases mem_insert.mp hit with eq|q
  · exact .inl eq.symm
  obtain ⟨e,m,eq⟩ := mem_image.mp q
  right
  apply card_lt_card
  refine ⟨fun j hj => mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hj).2).trans_le (le _)⟩,?_⟩
  intro sub
  have bad := (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ e,pos e m⟩))).2
  change 0 < debit f S t e at bad
  simp [debit,m,eq] at bad
end Directed.Routes
