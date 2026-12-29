import Cycles

noncomputable section
set_option autoImplicit false
namespace BBW
variable {V : Type} {E : V → V → Prop} {g : Weight V}
  {x y : V} {α : ℝ}

theorem Walk.start (w : Walk E x y) (hne : x ≠ y) :
    ∃ (z : V) (e : E x z) (q : Walk E z y), w = .cons e q := by
  cases w with
  | nil => exact (hne rfl).elim
  | cons e q => exact ⟨_,e,q,rfl⟩

theorem Walk.end_mem (w : Walk E x y) : y ∈ w.nodes := by
  induction w with
  | nil => simp [nodes]
  | cons e q ih => exact List.mem_cons_of_mem _ ih

theorem Walk.loop (w : Walk E x x) (hs : w.nodes.Nodup) : w = .nil x := by
  cases w with
  | nil => rfl
  | cons e q => exact ((List.nodup_cons.mp hs).1 q.end_mem).elim

theorem Walk.nonneg (w : Walk E x y) (pos : Positive E g) : 0 ≤ w.cost g := by
  induction w with
  | nil => exact le_refl _
  | cons e q ih => exact add_nonneg (pos e).le ih

def Gap (α : ℝ) (g : Weight V) (p : Path E x y) : Prop :=
  ∀ q : Path E x y, p ≠ q → α * p.val.cost g < q.val.cost g

def UniqueApprox (α : ℝ) (g : Weight V) (p : Path E x y) : Prop :=
  Shortest g p ∧ ∀ q : Path E x y, Approx α g q → p = q

theorem Gap.unique {p : Path E x y} (gap : Gap α g p) (ha : 1 ≤ α) (pos : Positive E g) :
    UniqueApprox α g p := by
  constructor
  · intro q
    by_cases eq : p = q
    · exact le_of_eq (congrArg (fun r : Path E x y => r.val.cost g) eq)
    exact le_trans (le_mul_of_one_le_left (p.val.nonneg pos) ha) (gap q eq).le
  · intro q hq
    by_contra ne
    exact (gap q ne).not_ge (hq p)

theorem UniqueApprox.keep [Fintype V] {p : Path E x y} (u : UniqueApprox α g p)
    {h : Weight V} (pres : OneSided E g h α) : Shortest h p := by
  obtain ⟨q,hq⟩ := shortest_exists h p
  exact (u.2 q (pres q hq)).symm ▸ hq

theorem exact_oneSided {h : Weight V} (pres : Preserves E g h) :
    OneSided E g h 1 := fun _ _ p hp => (approx_one g p).mpr (pres p hp)

end BBW
