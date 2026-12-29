import LiteralSweep
namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {B : Set (V × ℕ)}
  {a b D e K F Q Z T : ℕ} {I : Initial G H a b D e K F Q Z}
  {P : Ledger V} {xs : List (V × V)}

def Eligible (G : SimpleGraph V) (B : Set (V × ℕ)) (x y : V) :=
  Free G B x ∧ Free G B y ∧ x ≠ y ∧ G.Reachable x y

def Visits (G : SimpleGraph V) (B : Set (V × ℕ)) (xs : List (V × V)) :=
  ∀ x y, Eligible G B x y → (x,y) ∈ xs ∨ (y,x) ∈ xs

/-- A list containing only eligible pairs, exactly once per unordered pair. -/
theorem eligible_list (G : SimpleGraph V) (B : Set (V × ℕ)) :
    ∃ xs : List (V × V), Visits G B xs ∧ xs.Nodup ∧
      ∀ p ∈ xs, Eligible G B p.1 p.2 ∧ (p.2,p.1) ∉ xs := by
  classical
  let f := Fintype.equivFin V
  let Q := univ.filter fun p : V × V => Eligible G B p.1 p.2 ∧ f p.1 < f p.2
  have mem (x y : V) : (x,y) ∈ Q.toList ↔ Eligible G B x y ∧ f x < f y := by
    simp [Q]
  refine ⟨Q.toList,?_,nodup_toList Q,?_⟩
  · intro x y h
    rcases lt_or_gt_of_ne (f.injective.ne h.2.2.1) with l|g
    · exact Or.inl ((mem x y).mpr ⟨h,l⟩)
    exact Or.inr ((mem y x).mpr ⟨⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.symm⟩,g⟩)
  rintro ⟨x,y⟩ h
  obtain ⟨ok,lt⟩ := (mem x y).mp h
  exact ⟨ok,fun z => lt.not_gt ((mem y x).mp z).2⟩

theorem Checked.eligible {J : SimpleGraph V} (run : Checked I T xs P)
    (done : Visits G I.B xs) (le : J ≤ G)
    (pay : ∀ c, ∀ p ∈ P c, J.edist p.1 p.2 = G.edist p.1 p.2) :
    Spans G (H ⊔ J) (2*radiusCost b D + T) := by
  have ij : H ≤ H ⊔ J := le_sup_left
  have lj : J ≤ H ⊔ J := le_sup_right
  have realized (c) (p) (h : p ∈ P c) : (H ⊔ J).edist p.1 p.2 ≤ G.edist p.1 p.2 :=
    (SimpleGraph.edist_anti lj).trans (pay c p h).le
  apply lemma_nineteen (B := I.B) (D := radiusCost b D) (A := T) (sup_le I.sub le)
  · intro c r hc u v hu hv
    exact (SimpleGraph.edist_anti ij).trans (I.guardB c r hc u v hu hv)
  · intro c r hc x hx y hy
    exact (SimpleGraph.edist_anti ij).trans (I.cheapB c r hc x hx y hy)
  have served (x y : V) (fx : Free G I.B x) (fy : Free G I.B y) (hr : G.Reachable x y)
      (mem : (x,y) ∈ xs) : (H ⊔ J).edist x y ≤ G.edist x y + T := by
    obtain ⟨w,e⟩ := hr.exists_walk_length_eq_edist
    have p := run.service (x,y) mem fx fy w.length e.symm
    rw [← e,← Nat.cast_add]
    exact p.realize ij realized
  intro x y fx fy
  by_cases hr : G.Reachable x y
  · by_cases eq : x = y
    · simp [eq]
    rcases done x y ⟨fx,fy,eq,hr⟩ with h|h
    · exact served x y fx fy hr h
    rw [SimpleGraph.edist_comm, G.edist_comm]
    exact served y x fy fx hr.symm h
  rw [SimpleGraph.edist_eq_top_of_not_reachable hr,top_add]
  exact le_top
end Better.Balls
