import Directed
import Undirected
noncomputable section
set_option autoImplicit false
namespace BBW
variable {V : Type} {E : V → V → Prop} {x y : V}
variable {w : Weight V} {a d : ℝ}
theorem rescale_cost (p : Walk E x y) (d : ℝ) :
    p.cost (fun u v => w u v / d) = p.cost w / d := by
  induction p with
  | nil => simp [Walk.cost]
  | cons _ _ ih => rw [Walk.cost,Walk.cost,ih,add_div]

theorem rescale_unique (hd : 0 < d) {p : Path E x y}
    (u : UniqueApprox a w p) : UniqueApprox a (fun s t => w s t / d) p := by
  constructor
  · intro q
    rw [rescale_cost,rescale_cost]
    exact div_le_div_of_nonneg_right (u.1 q) hd.le
  · intro q h
    apply u.2 q
    intro r
    have t := h r
    rw [rescale_cost,rescale_cost,← mul_div_assoc] at t
    exact (div_le_div_iff_of_pos_right hd).mp t

namespace Cycles.Directed
variable {N : ℕ} {i j : Level N} {α : ℝ}

/-- Free crossings as in §2 before footnote 6. -/
def free (α : ℝ) (x y : Node N 3) : ℝ := if x.1 = y.1 then t α x.1 else 0

theorem charge {u v : Node N 3} (p : Walk D u v) :
    p.cost (g α) = p.cost (free α) + ((v.1.val : ℝ)-u.1.val)/2 := by
  induction p with
  | nil => simp [Walk.cost]
  | @cons b c z e q ih =>
    rw [Walk.cost,Walk.cost,ih]
    rcases e with (⟨he,_⟩ | ⟨he,_⟩) | ⟨h,_⟩
    · simp [g,free,he]; ring
    · have ne : b.1 ≠ c.1 := by
        intro eq; unfold Next at he; rw [eq] at he; omega
      unfold Next at he
      simp [g,free,ne,he]; ring
    · contradiction

theorem free_unique (ha : 1 ≤ α) (hij : Next i j) (a : Fin 3) :
    UniqueApprox α (free α) (blue tri False hij a) := by
  have cost (p : Path D (i,a) (j,tri.r (tri.r (tri.c a)))) :
      p.val.cost (g α) = p.val.cost (free α) + 1/2 := by
    rw [charge]
    unfold Next at hij
    simp [hij]
  have u := lemma23 ha hij a
  constructor
  · intro q
    have l := u.1 q
    rw [cost,cost] at l
    linarith
  · intro q h
    apply u.2 q
    intro r
    rw [cost,cost]
    linarith [h r]

theorem printed23 (ha : 1 ≤ α) (hij : Next i j) (a : Fin 3) :
    UniqueApprox α (fun x y => free α x y / (3*α)^(N+1)) (blue tri False hij a) :=
  rescale_unique (by positivity) (free_unique ha hij a)

theorem printed21 (hij : Next i j) (a : Fin 3) :
    UniqueApprox 1 (fun x y => free 1 x y / (3*1)^(N+1)) (blue tri False hij a) :=
  printed23 le_rfl hij a

theorem normalized {b : ℝ} (hb : 0 < b) (i : Level N) :
    b^(N-i.val) / b^(N+1) = 1 / b^(i.val+1) := by
  rw [div_eq_div_iff (by positivity) (by positivity),← pow_add,one_mul]
  congr 1
  omega

end Cycles.Directed
namespace Cycles.Undirected
variable {N : ℕ} {i j : Level N}
theorem printed31 (hij : Next i j) (a : Fin 5) :
    UniqueApprox 1 (fun x y => g false x y / 3^(N+1)) (blue pent True hij a) :=
  rescale_unique (by positivity) (lemma31 hij a)
theorem printed33 (hij : Next i j) (a : Fin 5) :
    UniqueApprox (13/12) (fun x y => g true x y / 3^(N+1)) (blue pent True hij a) :=
  rescale_unique (by positivity) (lemma33 hij a)
end Cycles.Undirected
end BBW
