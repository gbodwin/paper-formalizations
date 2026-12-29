import Directed.TapeLaw
noncomputable section
namespace Directed.Adaptive
open Finset Witness
variable {V : Type} [Fintype V] [LinearOrder V]
abbrev Pair (V : Type) := V × V
abbrev Weights (V : Type) := Pair V → V → ℝ

def dist (G : V → V → Prop) [DecidableRel G] (w : Weights V) (j : Pair V) :=
  Program.metric G (w j) j.1

def W (P : Finset (Pair V)) (U : Finset V) (w : Weights V) :=
  ∑ j ∈ P, ∑ x ∈ U, w j x
def Q (P : Finset (Pair V)) (d : Weights V) (p : Pair V) :=
  ∑ j ∈ P, gain (d j) p.1 p.2

def OK (G : V → V → Prop) (P : Finset (Pair V)) (U : Finset V)
    (w : Weights V) (B : ℝ) := Valid G (fun j : ↥P => j.val) U (fun j : ↥P => w j.val) B

variable {G : V → V → Prop} [DecidableRel G] {w d : Weights V} {B : ℝ}
    {P : Finset (Pair V)} {U : Finset V}

omit [Fintype V] [LinearOrder V] in
theorem W_eq (P : Finset (Pair V)) (U : Finset V) (w : Weights V) :
    W P U w = mass U (fun j : ↥P => w j.val) := by
  rw [W,mass,univ_eq_attach,sum_attach P (fun j => ∑ x ∈ U, w j x)]

omit [Fintype V] [LinearOrder V] in
theorem Q_eq (P : Finset (Pair V)) (d : Weights V) (p : Pair V) :
    Q P d p = value (fun j : ↥P => d j.val) p.1 p.2 := by
  rw [Q,value,univ_eq_attach,sum_attach P (fun j => gain (d j) p.1 p.2)]

/-- For each demand the exact half-open law at all relevant breakpoints.
A single law works simultaneously for all future test pairs. -/
structure Levels (u f : V → ℝ) where
  law : Law ℝ
  range : ∀ i, 0 ≤ law.out i ∧ law.out i < 1
  exactLaw : ∀ x y, x ∈ insert 0 (univ.image f ∪ univ.image fun v => min 1 (f v+u v)) →
    y ∈ insert 1 (univ.image f ∪ univ.image fun v => min 1 (f v+u v)) →
    law.mean (fun t => if x ≤ t ∧ t < y then 1 else 0) = max 0 (y-x)

omit [LinearOrder V] [DecidableRel G] in
theorem levels_exist {u f : V → ℝ} {a b : V} (hu : ∀ x, 0 ≤ u x) (hf : Label G u f a b) :
    Nonempty (Levels u f) := by
  let g x := min 1 (f x+u x)
  let S := insert 0 (insert 1 (univ.image f ∪ univ.image g))
  have hs : ∀ x ∈ S, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    rcases mem_insert.mp hx with rfl | h
    · simp
    rcases mem_insert.mp h with rfl | h
    · simp
    rcases mem_union.mp h with h | h
    · obtain ⟨y,_,rfl⟩ := mem_image.mp h
      exact ⟨hf.lo y,hf.hi y⟩
    obtain ⟨y,_,rfl⟩ := mem_image.mp h
    exact ⟨le_min zero_le_one (add_nonneg (hf.lo _) (hu _)),min_le_left _ _⟩
  obtain ⟨T,μ,ht,hm,hp⟩ := sample S hs
  let q : Law ℝ := ⟨↥T,fun i => μ i.val,Subtype.val,fun i => (ht _ i.property).2.2.le,
    by simpa [sum_attach] using hm⟩
  refine ⟨q,fun i => ⟨(ht _ i.property).1,(ht _ i.property).2.1⟩,?_⟩
  intro x y hx hy
  have sx : x ∈ S := by
    rcases mem_insert.mp hx with rfl | h
    · exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_insert_of_mem h)
  have sy : y ∈ S := mem_insert_of_mem hy
  change (∑ i : ↥T, μ i.val * (if x ≤ i.val ∧ i.val < y then 1 else 0)) = _
  simp only [mul_ite,mul_one,mul_zero,univ_eq_attach]
  exact (sum_attach T (fun t => if x ≤ t ∧ t < y then μ t else 0)).trans (hp x sx y sy)

variable {u f : V → ℝ}

omit [LinearOrder V] in
theorem crossed (t : Levels u f) (H : Finset (Pair V)) :
    t.law.mean (fun z => ((covers H f z).card:ℝ)) = ∑ p ∈ H, gain f p.1 p.2 := by
  simp only [covers,← sum_boole]
  rw [t.law.swap H (fun p z => if f p.1 ≤ z ∧ z < f p.2 then 1 else 0)]
  exact sum_congr rfl fun p _ => t.exactLaw _ _
    (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem f (mem_univ _))))
    (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem f (mem_univ _))))

omit [LinearOrder V] in
theorem price (t : Levels u f) (hu : ∀ x, 0 ≤ u x) (U : Finset V) :
    t.law.mean (fun z => ((hit U u f z).card:ℝ)) ≤ ∑ x ∈ U, u x := by
  simp only [hit,← sum_boole]
  rw [t.law.swap U (fun x z => if f x ≤ z ∧ z < f x+u x then 1 else 0)]
  apply sum_le_sum
  intro x _
  have e := t.exactLaw (f x) (min 1 (f x+u x))
    (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem f (mem_univ _))))
    (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ x))))
  refine le_trans (t.law.mono ?_) (e.trans_le (max_le (hu x) (sub_le_iff_le_add'.mpr (min_le_right _ _))))
  intro i
  simp [(t.range i).2]
end Directed.Adaptive
