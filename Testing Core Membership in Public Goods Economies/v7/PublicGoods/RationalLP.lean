import PublicGoods.Recover
set_option autoImplicit false
namespace PublicGoods.Exact
variable {n : ℕ}

structure Answer (n : ℕ) where
  point : QV n
  value : ℚ
  volume : ℕ

/-- Upper cap 1 suffices for all utility gains in the model. -/
def solve : List (Fin n) → List (Row n) → Answer n
  | [], rs => ⟨0, (1 :: rs.map Row.bias).min (by simp),rs.length⟩
  | i::ids, rs =>
    let a := solve ids (cut i rs)
    ⟨Function.update a.point i (recover i rs a.point a.value),a.value,rs.length + a.volume⟩

def Free (ids : List (Fin n)) (x : RV n) := ∀ j, j ∉ ids → x j = 0

theorem extend_point {ids : List (Fin n)} {x : RV n} {t : ℝ} (i : Fin n)
    (hx : x ∈ Box) (hf : Free ids x) (ht : 0 ≤ t) (hu : t ≤ 1) :
    Function.update x i t ∈ Box ∧ Free (i::ids) (Function.update x i t) := by
  refine ⟨⟨fun j => ?_,fun j => ?_⟩,fun j hj => ?_⟩
  · by_cases e : j = i
    · simpa [e] using ht
    simpa [e] using hx.1 j
  · by_cases e : j = i
    · simpa [e] using hu
    simpa [e] using hx.2 j
  simp only [List.mem_cons,not_or] at hj
  simp [hj.1,hf j hj.2]

def Optimal (ids : List (Fin n)) (rs : List (Row n)) (a : Answer n) :=
  liftQ a.point ∈ Box ∧ Free ids (liftQ a.point) ∧ (a.value : ℝ) ≤ 1 ∧
  Holds rs (liftQ a.point) a.value ∧
  ∀ x ∈ Box, Free ids x → ∀ z : ℝ, z ≤ 1 → Holds rs x z → z ≤ a.value

theorem solution (ids : List (Fin n)) (rs : List (Row n)) :
    Optimal ids rs (solve ids rs) := by
  induction ids generalizing rs with
  | nil =>
    let bs := (1 : ℚ) :: rs.map Row.bias
    have hm : bs.min (by simp [bs]) ∈ bs := List.min_mem _
    have hz : liftQ (0 : QV n) = 0 := by ext; simp [liftQ]
    rw [Optimal,solve]
    dsimp only
    rw [hz]
    refine ⟨Economy.zero_box,fun _ _ => rfl,
      by exact_mod_cast (List.min_le_of_mem (by simp [bs] : (1:ℚ) ∈ bs)),?_,?_⟩
    · intro r hr
      have h : r.bias ∈ bs := List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
      simpa [Row.eval] using (Rat.cast_le.mpr (List.min_le_of_mem h) : (bs.min _ : ℝ) ≤ r.bias)
    intro x _ hf z h1 h
    have ex : x = 0 := by ext j; exact hf j (by simp)
    subst x
    change z ≤ (bs.min _ : ℝ)
    rcases List.mem_cons.mp hm with e | e
    · simpa [e] using h1
    obtain ⟨r,hr,er⟩ := List.mem_map.mp e
    rw [← er]
    simpa [Row.eval] using h r hr
  | cons i ids ih =>
    obtain ⟨hx,hf,h1,hz,hub⟩ := ih (cut i rs)
    obtain ⟨hl,hu,hh⟩ := restore hz
    obtain ⟨hb,hs⟩ := extend_point i hx hf hl hu
    rw [Optimal,solve]
    dsimp only
    rw [lift_update] at hh
    rw [lift_update]
    refine ⟨hb,hs,h1,hh,?_⟩
    intro x hx' hf' z h1' hz'
    refine hub (Function.update x i 0) ?_ ?_ z h1' (project i hx' hz')
    · exact (extend_point i hx' hf' le_rfl zero_le_one).1
    intro j hj
    by_cases e : j = i
    · simp [e]
    rw [Function.update_of_ne e]
    exact hf' j (by simp [e,hj])

/-- Total number of rows across all projection levels, including the initial and final lists. -/
def budget (m : ℕ) : ℕ → ℕ
  | 0 => m
  | k+1 => m + budget (m+m*m) k

theorem budget_self (m k : ℕ) : m ≤ budget m k := by
  cases k <;> simp [budget]

theorem volume_bound {ids : List (Fin n)} {rs : List (Row n)} {m k : ℕ}
    (hm : rs.length ≤ m) (hk : ids.length ≤ k) :
    (solve ids rs).volume ≤ budget m k := by
  induction ids generalizing rs m k with
  | nil => exact hm.trans (budget_self m k)
  | cons i ids ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [solve,budget]
      exact Nat.add_le_add hm (ih ((cut_length i rs).trans
        (Nat.add_le_add hm (Nat.mul_le_mul hm hm))) (Nat.le_of_succ_le_succ hk))

end PublicGoods.Exact
