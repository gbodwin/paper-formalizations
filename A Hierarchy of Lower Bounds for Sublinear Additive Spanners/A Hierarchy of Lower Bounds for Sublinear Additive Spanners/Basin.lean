import Hierarchy.StrictBalls
set_option autoImplicit false
open scoped Classical
open Finset Hierarchy Hierarchy.Upper Hierarchy.Upper.Promote
noncomputable section
namespace Basin36
variable {V : Type} [Fintype V] {G : Graph V} {A B : Finset V} {p : ℝ}

/-- All sources, but only sampled destinations, within strict balls. -/
def requests (G : Graph V) (A B : Finset V) : Edges V :=
  (pairs G (↑(univ : Finset V)) B).filter (fun t => t.2 ∈ A)

theorem inside {x y : V} {m : ℕ} (U W : Set V) (hx : x ∈ U) (hy : y ∈ U)
    (g : Near G x y m) (d : ¬ Access G W m x) : (x,y) ∈ pairs G U W :=
  mem_filter.mpr ⟨mem_univ _,hx,hy,m,g,d⟩

theorem mark {x y : V} {m : ℕ} (hy : y ∈ A) (g : Near G x y m)
    (d : ¬ Access G B m x) : (x,y) ∈ requests G A B :=
  mem_filter.mpr ⟨inside _ _ (mem_univ _) (mem_univ _) g d,hy⟩

theorem forest (G : Graph V) (A B : Finset V) :
    ∃ E : Edges V, E.card ≤ (requests G A B).card ∧
      (∀ t ∈ E, G.adj t.1 t.2) ∧
      ∀ x y : V, y ∈ A → ∀ m, Near G x y m → ¬ Access G B m x →
        Near (subgraph G E) x y m := by
  choose f hf using fun x y : V => next_step G {y} x
  let D := (requests G A B).image fun t => (t.1,f t.1 t.2)
  let E := D.filter fun t => G.adj t.1 t.2
  refine ⟨E,(card_filter_le _ _).trans card_image_le,fun _ h => (mem_filter.mp h).2,?_⟩
  intro x y hy m
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih =>
    intro g far
    by_cases e : x = y
    · subst x
      exact (Near.refl _ _).weaken (by omega)
    obtain ⟨a,h,z,hz,b⟩ := hf x y m e ⟨y,rfl,g⟩
    change z = y at hz
    subst z
    have mbr : (x,f x y) ∈ D := mem_image.mpr ⟨(x,y),mark hy g far,rfl⟩
    have edge : (subgraph G E).adj x (f x y) := ⟨a,Or.inl (mem_filter.mpr ⟨mbr,a⟩)⟩
    have no : ¬ Access G B (m-1) (f x y) := by
      rintro ⟨u,hu,c⟩
      exact far ⟨u,hu,((AdjNear a).trans c).weaken (by omega)⟩
    exact ((AdjNear edge).trans (ih (m-1) (by omega) _ b no)).weaken (by omega)

theorem conditional (G : Graph V) (A : Finset V) (h : 0 ≤ p) (k : p ≤ 1) :
    p * avg A p (fun B => ((requests G A B).card:ℝ)) ≤ (1-p)*Fintype.card V := by
  let T := A.powerset.sigma (fun B => requests G A B)
  let f : Finset V × V → ℝ := fun q => (1-p)*mass A p q.1
  have sub : T.image code ⊆ A.powerset ×ˢ (univ : Finset V) := by
    intro q b
    obtain ⟨⟨B,x,y⟩,t,rfl⟩ := mem_image.mp b
    obtain ⟨a,c⟩ := mem_sigma.mp t
    have hy := (mem_filter.mp c).2
    exact mem_product.mpr ⟨mem_powerset.mpr (insert_subset hy (mem_powerset.mp a)),mem_univ _⟩
  have inj : Set.InjOn code (T : Set (Key V)) := by
    rintro ⟨B,x,y⟩ b ⟨C,u,z⟩ c e
    change (insert y B,x) = (insert z C,u) at e
    obtain ⟨a,rfl⟩ := Prod.mk.inj e
    have m : (x,y) ∈ requests G A B := (mem_sigma.mp b).2
    have n : (x,z) ∈ requests G A C := (mem_sigma.mp c).2
    obtain ⟨rfl,rfl⟩ := recover (A := (univ : Finset V)) (mem_filter.mp m).1 (mem_filter.mp n).1 a
    rfl
  calc
    _ = ∑ t ∈ T, p * mass A p t.1 := by
      rw [sum_sigma,avg,mul_sum]
      apply sum_congr rfl
      intro B _
      simp only [sum_const,nsmul_eq_mul]
      ring
    _ = ∑ t ∈ T.image code, f t := by
      rw [sum_image inj]
      apply sum_congr rfl
      rintro ⟨B,x,y⟩ b
      obtain ⟨a,c⟩ := mem_sigma.mp b
      have m : (x,y) ∈ requests G A B := c
      exact shift p (mem_powerset.mp a) (mem_filter.mp m).2 (outside (A := (univ : Finset V)) (mem_filter.mp m).1)
    _ ≤ ∑ t ∈ A.powerset ×ˢ (univ : Finset V), f t :=
      sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => mul_nonneg (sub_nonneg.mpr k) (pos h k _ _)
    _ = _ := by
      rw [sum_product]
      simp only [f,card_univ,sum_const,nsmul_eq_mul,← mul_sum,total]
      ring


/-- Nested independent samples of respective marginal rates q and r.
Each ordered pair stored is one input edge. A reversed duplicate can only lower cost. -/
theorem exact_cost (G : Graph V) {q r : ℝ}
    (hq : 0 < q) (hq' : q ≤ 1) (hr : 0 < r) (hr' : r ≤ q) :
    ∃ E : Finset V → Finset V → Edges V,
      (∀ A B, (∀ t ∈ E A B, G.adj t.1 t.2) ∧
        ∀ x y : V, y ∈ A → ∀ m, Near G x y m → ¬ Access G B m x →
          Near (subgraph G (E A B)) x y m) ∧
      avg univ q (fun A => avg A (r/q) (fun B => ((E A B).card:ℝ))) ≤
        (Fintype.card V:ℝ)*(q-r)/r := by
  choose E cost adj ok using forest G
  refine ⟨E,fun A B => ⟨adj A B,ok A B⟩,?_⟩
  have hp : 0 < r/q := by positivity
  have hp' : r/q ≤ 1 := (div_le_one hq).mpr hr'
  refine le_trans ?_ (const (univ : Finset V) q ((Fintype.card V:ℝ)*(q-r)/r)).le
  apply Promote.mono hq.le hq'
  intro A _
  refine le_trans (Promote.mono hp.le hp' (g := fun B => ((requests G A B).card:ℝ))
    (fun B _ => Nat.cast_le.mpr (cost A B))) ?_
  apply le_of_mul_le_mul_left _ hp
  refine (conditional G A hp.le hp').trans ?_
  apply le_of_eq
  field_simp

/-- Full eligibility at the printed budget when q-r ≤ C q². The witness works
with every initial edge set and gives exact paths, including at equality of rates. -/
theorem full (G : Graph V) {q r C : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    (hr : 0 < r) (hr' : r ≤ q) (h : q-r ≤ C*q^2) :
    ∃ E : Finset V → Finset V → Edges V,
      (∀ A B, (∀ t ∈ E A B, G.adj t.1 t.2) ∧ ∀ D : Edges V,
        ∀ x ∈ A, ∀ y ∈ A, ∀ m, Near G x y m → ¬ Access G B m x →
          Near (subgraph G (D ∪ E A B)) x y m) ∧
      avg univ q (fun A => avg A (r/q) (fun B => ((E A B).card:ℝ))) ≤
        C*((Fintype.card V:ℝ)*q^2/r) := by
  obtain ⟨E,fit,b⟩ := exact_cost G hq hq' hr hr'
  refine ⟨E,fun A B => ⟨(fit A B).1,?_⟩,b.trans ?_⟩
  · intro D x _ y hy m p d
    exact ((fit A B).2 x y hy m p d).lift (Upper.mono subset_union_right)
  · apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h
      (Nat.cast_nonneg (Fintype.card V))) hr.le)
    exact le_of_eq (by ring)
end Basin36
end
