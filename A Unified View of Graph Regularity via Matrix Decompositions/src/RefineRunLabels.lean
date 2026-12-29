import RefineRunCalibration

open Finset
namespace GraphRegularity.RefineRun
variable {V J : Type} [Fintype V] {n : ℕ}

/-- Use one plus a vertex index, reserving zero for a missing match. -/
def candidate (e : V ≃ Fin n) (D : V × V → Bool) (i j : V) : Measured ℕ :=
  binary (fun ok v => if ok then v else 0) (load D (i,j))
    (unary (fun x : Fin n => x.val+1) (load e j))

/-- One maximum per candidate, including the initial comparison to zero. -/
def name (e : V ≃ Fin n) (D : V × V → Bool) (i : V) : Measured ℕ :=
  let C := tab e (candidate e D i)
  (univ.sup C.1,C.2 + Fintype.card V * 2)

def labels (e : V ≃ Fin n) (D : V × V → Bool) := tab e (name e D)

theorem name_cost (e : V ≃ Fin n) (D : V × V → Bool) (i : V) :
    (name e D i).2 = Fintype.card V * 7 + Fintype.card V * 2 := by
  unfold name
  dsimp only
  rw [tab_cost _ _ (c:=4) (fun _ => rfl)]

theorem labels_cost (e : V ≃ Fin n) (D : V × V → Bool) :
    (labels e D).2 = let m := Fintype.card V; m*(m*7+m*2+3) := by
  exact tab_cost e _ (name_cost e D)

theorem name_eq (e : V ≃ Fin n) (D : V × V → Bool) (i : V) :
    (name e D i).1 = univ.sup (fun j => if D (i,j) then (e j).val+1 else 0) := by
  apply sup_congr rfl
  intro j _
  rw [tab_eq]
  rfl

theorem represented (e : V ≃ Fin n) (D : V × V → Bool) (i : V) (h : D (i,i) = true) :
    ∃ j, D (i,j) = true ∧ (labels e D).1 i = (e j).val+1 := by
  let f := fun j => if D (i,j) then (e j).val+1 else 0
  obtain ⟨j,_,hj⟩ := univ.exists_mem_eq_sup ⟨i,mem_univ i⟩ f
  have hp : 0 < univ.sup f := lt_of_lt_of_le
    (show 0 < f i by simp [f,h]) (le_sup (mem_univ i))
  have hd : D (i,j) = true := by
    by_contra hn
    rw [hj] at hp
    simp [f,hn] at hp
  refine ⟨j,hd,?_⟩
  unfold labels
  rw [tab_eq,name_eq]
  exact hj.trans (by simp [f,hd])

theorem labels_eq (e : V ≃ Fin n) {D : V × V → Bool} {f : V → J}
    (h : ∀ p, D p = true ↔ f p.1 = f p.2) (i j : V) :
    (labels e D).1 i = (labels e D).1 j ↔ f i = f j := by
  constructor
  · intro eq
    obtain ⟨a,ha,ea⟩ := represented e D i ((h (i,i)).mpr rfl)
    obtain ⟨b,hb,eb⟩ := represented e D j ((h (j,j)).mpr rfl)
    rw [ea,eb] at eq
    have ab : a = b := e.injective (Fin.ext (Nat.succ.inj eq))
    subst b
    exact ((h _).mp ha).trans ((h _).mp hb).symm
  · intro eq
    unfold labels
    rw [tab_eq,tab_eq,name_eq,name_eq]
    apply sup_congr rfl
    intro a _
    have h₁ : D (i,a) = true ↔ f i = f a := h (i,a)
    have h₂ : D (j,a) = true ↔ f j = f a := h (j,a)
    have hh : D (i,a) = D (j,a) := by
      apply Bool.eq_iff_iff.mpr
      rw [h₁,h₂,eq]
    rw [hh]

end GraphRegularity.RefineRun
