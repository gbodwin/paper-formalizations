import DAG
import Unique
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false
namespace BBW.Grid
abbrev Ix (L : ℕ) := Fin (L+1)
abbrev V (L : ℕ) := Ix L × Ix L
variable {L : ℕ} {x y z : V L}

def E (x y : V L) : Prop :=
  (x.1.val = y.1.val+1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ y.2.val = x.2.val+1)

theorem dag : Acyclic (@E L) := by
  apply acyclic_of_rank (fun p => L - p.1.val + p.2.val)
  intro a b h
  rcases h with ⟨h,k⟩|⟨k,h⟩ <;> rw [k] <;> omega

theorem mono (p : Walk E x y) :
    y.1.val ≤ x.1.val ∧ x.2.val ≤ y.2.val := by
  induction p with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons e _ ih =>
    rcases e with ⟨h,k⟩ | ⟨k,h⟩ <;> rw [k] <;> omega

/-- Every vertical edge precedes every horizontal one. -/
def Fast : {u v : V L} → Walk E u v → Prop
  | _, _, .nil _ => True
  | u, v, .cons (y := w) _ p => (u.1 = w.1 → u.1 = v.1) ∧ Fast p

theorem fast_first {b : V L} {e : E x b} {p : Walk E b y}
    (h : Fast (.cons e p)) :
    (x.1.val = b.1.val+1 ∧ x.2 = b.2 ∧ y.1.val < x.1.val) ∨
    (x.1 = b.1 ∧ b.2.val = x.2.val+1 ∧ x.1 = y.1) := by
  rcases e with ⟨a,b'⟩ | ⟨a,b'⟩
  · exact Or.inl ⟨a,b',by have := (mono p).1; omega⟩
  · exact Or.inr ⟨a,b',h.1 a⟩

theorem fast_unique {p q : Walk E x y} (hp : Fast p) (hq : Fast q) : p = q := by
  induction p with
  | nil => exact (q.loop (q.simple dag)).symm
  | @cons a b c e p ih =>
    have hne : a ≠ c := by intro eq; subst c; exact dag e p
    obtain ⟨d,f,r,rfl⟩ := q.start hne
    have he : b = d := by
      rcases fast_first hp with ⟨h,k,t⟩|⟨k,h,t⟩ <;>
        rcases fast_first hq with ⟨u,v,w⟩|⟨v,u,w⟩
      · exact Prod.ext (Fin.ext (by omega)) (k.symm.trans v)
      · rw [w] at t; omega
      · rw [t] at w; omega
      · exact Prod.ext (k.symm.trans v) (Fin.ext (by omega))
    subst d
    exact congrArg (Walk.cons e) (ih hp.2 hq.2)

theorem route (x y : V L) (h : y.1.val ≤ x.1.val) (k : x.2.val ≤ y.2.val) :
    ∃ p : Walk E x y, Fast p := by
  by_cases hv : y.1.val < x.1.val
  · let z : V L := (⟨x.1.val-1,by omega⟩,x.2)
    have hz : x.1.val = z.1.val+1 := by simp [z]; omega
    have e : E x z := Or.inl ⟨hz,rfl⟩
    obtain ⟨q,hq⟩ := route z y (by omega) k
    exact ⟨.cons e q,fun eq => by rw [eq] at hz; omega,hq⟩
  have eq : x.1 = y.1 := Fin.ext (by omega)
  by_cases hh : x.2.val < y.2.val
  · let z : V L := (x.1,⟨x.2.val+1,by omega⟩)
    have e : E x z := Or.inr ⟨rfl,rfl⟩
    obtain ⟨q,hq⟩ := route z y h (by exact hh)
    exact ⟨.cons e q,fun _ => eq,hq⟩
  · have hxy : x = y := Prod.ext eq (Fin.ext (by omega))
    subst y
    exact ⟨.nil x,trivial⟩
termination_by x.1.val - y.1.val + (y.2.val - x.2.val)
decreasing_by all_goals simp; all_goals omega

def B (L : ℕ) (α : ℝ) : ℝ := α * ((L:ℝ)+1)
def col (L : ℕ) (α : ℝ) (j : ℕ) : ℝ := (B L α)^(2*j)
def g (α : ℝ) (x y : V L) : ℝ := if x.1 = y.1 then 1 else col L α x.2.val

variable {α : ℝ}
theorem base (ha : 1 < α) : 1 ≤ B L α := by
  unfold B
  exact one_le_mul_of_one_le_of_one_le ha.le (by simp)
theorem unit (ha : 1 < α) (j : ℕ) : 1 ≤ col L α j :=
  one_le_pow₀ (base ha)
theorem ge (ha : 1 < α) {j k : ℕ} (h : j ≤ k) : col L α j ≤ col L α k :=
  pow_le_pow_right₀ (base ha) (by omega)
theorem positive (ha : 1 < α) : Positive (@E L) (g α) := by
  intro u v _
  unfold g
  split
  · exact zero_lt_one
  · exact lt_of_lt_of_le zero_lt_one (unit ha _)

theorem pay (ha : 1 < α) (p : Walk E x y) (hv : y.1.val < x.1.val) :
    col L α x.2.val ≤ p.cost (g α) := by
  induction p with
  | nil => omega
  | @cons a b c e q ih =>
    rw [Walk.cost]
    rcases e with ⟨h,k⟩ | ⟨k,h⟩
    · have ne : a.1 ≠ b.1 := by intro he; rw [he] at h; omega
      simp [g,ne]
      exact q.nonneg (positive ha)
    · have hb := ih (by rw [← k]; exact hv)
      exact le_add_of_nonneg_of_le (positive ha (Or.inr ⟨k,h⟩)).le
        ((ge ha (by omega : a.2.val ≤ b.2.val)).trans hb)

theorem late (ha : 1 < α) (p : Walk E x y) (bad : ¬ Fast p) :
    col L α (x.2.val+1) ≤ p.cost (g α) := by
  induction p with
  | nil => exact (bad trivial).elim
  | @cons a b c e q ih =>
    rw [Walk.cost]
    have hp := (positive ha e).le
    by_cases hq : Fast q
    · have h : ¬ (a.1 = b.1 → a.1 = c.1) := fun h => bad ⟨h,hq⟩
      have hrow := (mono q).1
      rcases e with ⟨v,_⟩ | ⟨v,u⟩
      · exact (h (fun he => by rw [he] at v; omega)).elim
      · have hn : a.1 ≠ c.1 := fun he => h (fun _ => he)
        have hv : c.1.val < b.1.val := by
          have ne : b.1.val ≠ c.1.val := fun eq => hn (v.trans (Fin.ext eq))
          omega
        rw [← u]
        exact le_add_of_nonneg_of_le hp (pay ha q hv)
    · have hb : a.2.val + 1 ≤ b.2.val + 1 := by
        rcases e with ⟨_,k⟩|⟨_,k⟩
        · rw [k]
        · omega
      exact le_add_of_nonneg_of_le hp ((ge ha hb).trans (ih hq))

theorem fastCost (p : Walk E x y) (f : Fast p) :
    p.cost (g α) = ((x.1.val:ℝ)-y.1.val)*col L α x.2.val + ((y.2.val:ℝ)-x.2.val) := by
  induction p with
  | nil => simp [Walk.cost]
  | @cons a b c e q ih =>
    rw [Walk.cost,ih f.2]
    rcases fast_first f with ⟨h,k,_⟩|⟨k,h,t⟩
    · have ne : a.1 ≠ b.1 := by intro he; rw [he] at h; omega
      simp [g,ne,h,k]
      ring
    · simp [g,h,← k,← t]
      ring

theorem margin (ha : 1 < α) (p : Walk E x y) (f : Fast p) :
    α * p.cost (g α) < col L α (x.2.val+1) := by
  have hc : 1 ≤ col L α x.2.val := unit ha _
  have hp : 0 < col L α x.2.val := by linarith
  have hu : (x.1.val:ℝ) ≤ L := by exact_mod_cast Nat.le_of_lt_succ x.1.isLt
  have hv : (y.2.val:ℝ) ≤ L := by exact_mod_cast Nat.le_of_lt_succ y.2.isLt
  have hm : (x.1.val:ℝ)-y.1.val ≤ L := by linarith [Nat.cast_nonneg (α := ℝ) y.1.val]
  have hn : (y.2.val:ℝ)-x.2.val ≤ L := by linarith [Nat.cast_nonneg (α := ℝ) x.2.val]
  have hw : p.cost (g α) ≤ 2*L*col L α x.2.val := by
    rw [fastCost p f]
    linarith [mul_le_mul_of_nonneg_right hm hp.le,
      mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg L)]
  have hbase : α*(2*L) < B L α ^ 2 := by
    unfold B
    have hx : 2*(L:ℝ) < ((L:ℝ)+1)^2 := by nlinarith [sq_nonneg (L:ℝ)]
    have hh : α < α^2 := by nlinarith
    rw [mul_pow]
    exact (mul_lt_mul_of_pos_left hx (by linarith : 0 < α)).trans_le
      (mul_le_mul_of_nonneg_right hh.le (sq_nonneg _))
  have hcol : col L α (x.2.val+1) = (B L α)^2 * col L α x.2.val := by
    unfold col
    rw [Nat.mul_add,Nat.mul_one,pow_add,mul_comm]
  rw [hcol]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hw (show 0 ≤ α by linarith))
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_right hbase hp

theorem canonical (ha : 1 < α) (p : Path E x y) (f : Fast p.val) :
    UniqueApprox α (g α) p := by
  refine Gap.unique ?_ ha.le (positive ha)
  intro q ne
  have bad : ¬ Fast q.val := fun h => ne (Subtype.ext (fast_unique f h))
  exact (margin ha p.val f).trans_le (late ha q.val bad)

theorem both (ha : 1 < α) (h : y.1.val ≤ x.1.val) (k : x.2.val ≤ y.2.val) :
    ∃ p : Path E x y, Fast p.val ∧ UniqueApprox α (g α) p := by
  obtain ⟨p,f⟩ := route x y h k
  exact ⟨⟨p,p.simple dag⟩,f,canonical ha _ f⟩

theorem lemma51 (ha : 1 < α) (h : x.1.val = y.1.val+1) (k : x.2.val < y.2.val) :
    ∃ p : Path E x y, Fast p.val ∧ UniqueApprox α (g α) p :=
  both ha (by omega) k.le

theorem lemma52 (ha : 1 < α) (h : y.1.val < x.1.val) (k : y.2.val = x.2.val+1) :
    ∃ p : Path E x y, Fast p.val ∧ UniqueApprox α (g α) p :=
  both ha h.le (by omega)

end BBW.Grid
