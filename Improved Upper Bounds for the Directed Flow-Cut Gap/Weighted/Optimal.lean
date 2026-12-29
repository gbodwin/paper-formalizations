import Weighted.Exact
namespace Directed.Weighted
open Finset
variable {I J Z K : Type} [Fintype I] [DecidableEq I]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {M : Index I J Z → Row I J Z} {R : Finset (Finset I)} {c w : I → K}

def Minimizes (M : Index I J Z → Row I J Z) (c w : I → K) :=
  (∃ d, Holds M w d) ∧ ∀ u d, Holds M u d → bill c w ≤ bill c u

omit [DecidableEq I] [Fintype I] in
theorem trim (nn : ∀ x, 0 ≤ w x) (f : Covers R w) :
    Box (fun i => min (w i) 1) ∧ Covers R (fun i => min (w i) 1) := by
  refine ⟨⟨fun i => le_min (nn i) zero_le_one,fun _ => min_le_right _ _⟩,?_⟩
  intro S h
  by_cases q : ∃ x ∈ S, 1 ≤ w x
  · obtain ⟨i,r,e⟩ := q
    exact (le_min e le_rfl).trans
      (single_le_sum (f:=fun a => min (w a) 1) (fun a _ => le_min (nn a) zero_le_one) r)
  push Not at q
  exact (f S h).trans_eq (sum_congr rfl (fun i hi => (min_eq_left (q i hi).le).symm))

theorem best_iff (e : Exact M R K) (hc : ∀ x, 0 ≤ c x) :
    Minimizes M c w ↔ Box w ∧ ∃ f : ↥R → K, Optimal c w f := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨h,v⟩ := (e _).mp a
    obtain ⟨f,y,o⟩ := strong hc v.no_empty
    obtain ⟨d,r⟩ := (e _).mpr (trim o.2.1 o.2.2.1)
    refine ⟨h,f,o.1,h.1,v,le_antisymm (weak o.1 h.1 v) ?_⟩
    rw [o.2.2.2]
    exact (b _ d r).trans (sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (min_le_left _ _) (hc i)))
  rintro ⟨h,f,t⟩
  refine ⟨(e w).mpr ⟨h,t.2.2.1⟩,?_⟩
  intro u d hu
  obtain ⟨z,q⟩ := (e u).mp ⟨d,hu⟩
  exact t.bounds.2 u z.1 q

theorem feasible (e : Exact M R K) (hc : ∀ x, 0 ≤ c x) :
    (∃ u, Minimizes M c u) ↔ ∅ ∉ R := by
  constructor
  · rintro ⟨u,h⟩
    exact ((e u).mp h.1).2.no_empty
  intro h
  obtain ⟨f,w,t⟩ := strong hc h
  obtain ⟨box,g⟩ := trim t.2.1 t.2.2.1
  refine ⟨_,(best_iff e hc).mpr ⟨box,f,t.1,box.1,g,le_antisymm (weak t.1 box.1 g) ?_⟩⟩
  rw [t.2.2.2]
  exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hc i))

def Ratio (R : Finset (Finset I)) (n : ℕ) (c : I → K) (r s : K) (X : Finset I) :=
  ∀ Y, Hits R Y → ∑ i ∈ X, c i ≤ (∑ i ∈ Y, c i) * (allowance n * min r s)

theorem approximate {n C N : ℕ} {r s : K} {v : Finset I → Prop} {p : Plan (Finset I)}
    (e : Exact M R K) (hc : ∀ x, 0 ≤ c x) (h : Minimizes M c w)
    (hr : 1 ≤ r) (hs : 0 ≤ s)
    (a : Good C n N p v (Quality n c w r s))
    (map : ∀ X, v X → Hits R X) : Good C n N p (Hits R) (Ratio R n c r s) := by
  obtain ⟨_,f,g⟩ := (best_iff e hc).mp h
  have z : 0 ≤ min r s := le_min (by linarith) hs
  apply Good.map (f:=id) a map
  intro X _ cheap Y y
  have l := flow_le_cut g.1 y
  rw [g.2.2.2] at l
  exact cheap.trans (mul_le_mul_of_nonneg_right l (by positivity))
end Directed.Weighted
