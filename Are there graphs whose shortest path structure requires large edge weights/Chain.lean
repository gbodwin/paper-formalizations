import DAG

noncomputable section
set_option autoImplicit false
namespace BBW.Chain
variable {m : ℕ}
abbrev Vertex (m : ℕ) := Fin (m+1)
def first (m : ℕ) : Vertex m := ⟨0, Nat.succ_pos _⟩
def last (m : ℕ) : Vertex m := ⟨m, Nat.lt_succ_self _⟩
def Arc (x y : Vertex m) : Prop := y.val = x.val+1 ∨ (x = first m ∧ y = last m)
def unitChain (x y : Vertex m) : ℝ :=
  if y.val = x.val+1 then 1 else (m : ℝ)+1

theorem dag (hm : 2 ≤ m) : Acyclic (@Arc m) := by
  apply acyclic_of_rank Fin.val
  intro x y e
  rcases e with h | ⟨rfl,rfl⟩
  · omega
  · change 0 < m
    omega

theorem positive : Positive (@Arc m) unitChain := by
  intro x y _
  unfold unitChain
  split
  · exact zero_lt_one
  · exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one

/-- The walk from the first vertex to j following unit edges. -/
theorem line (j : ℕ) (hj : j ≤ m) :
    ∃ p : Walk Arc (first m) (⟨j,by omega⟩ : Vertex m), p.cost unitChain = j := by
  induction j with
  | zero => exact ⟨.nil _,by simp [Walk.cost]⟩
  | succ j ih =>
    have hj' : j ≤ m := by omega
    obtain ⟨p,hp⟩ := ih hj'
    have e : Arc (⟨j,by omega⟩ : Vertex m) ⟨j+1,by omega⟩ := Or.inl rfl
    refine ⟨p.append (.cons e (.nil _)),?_⟩
    have app {a b c : Vertex m} (q : Walk Arc a b) (r : Walk Arc b c) :
        (q.append r).cost unitChain = q.cost unitChain + r.cost unitChain := by
      induction q with
      | nil => simp [Walk.append,Walk.cost]
      | cons _ _ ih => rw [Walk.append, Walk.cost, ih, Walk.cost, add_assoc]
    rw [app,hp,Walk.cost,Walk.cost]
    simp [unitChain]

/-- A cheap shortcut pays for every unit of displacement at its average cost. -/
theorem amortize (h : Weight (Vertex m)) {k : ℝ} (least : Least Arc h k)
    (cheap : h (first m) (last m) ≤ (m : ℝ)*k)
    {u v : Vertex m} (p : Walk Arc u v) :
    ((v.val : ℝ) - u.val) * h (first m) (last m) ≤ (m : ℝ) * p.cost h := by
  induction p with
  | nil => simp [Walk.cost]
  | @cons a b c e q ih =>
    have he : ((b.val : ℝ) - a.val) * h (first m) (last m) ≤ (m : ℝ) * h a b := by
      rcases e with hj | ⟨rfl,rfl⟩
      · have hw := cheap.trans (mul_le_mul_of_nonneg_left (least.2 (Or.inl hj)) (Nat.cast_nonneg _))
        rw [hj,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,one_mul]
        exact hw
      · simp [first,last]
    rw [Walk.cost]
    linarith

theorem figure2 (hm : 2 ≤ m) {h : Weight (Vertex m)}
    (pres : Preserves Arc unitChain h) {r : ℝ} (ar : Aspect Arc h r) :
    (m : ℝ) < r := by
  obtain ⟨pos,k,M,lo,hi,rfl⟩ := ar
  obtain ⟨a,b,e,rfl⟩ := lo.1
  apply (lt_div_iff₀ (pos e)).mpr
  have jump : Arc (first m) (last m) := Or.inr ⟨rfl,rfl⟩
  apply lt_of_lt_of_le _ (hi.2 jump)
  by_contra! cheap
  let p : Walk Arc (first m) (last m) := .cons jump (.nil _)
  have sh : Shortest h (⟨p,p.simple (dag hm)⟩ : Path Arc (first m) (last m)) := by
    intro q
    have hav := amortize h lo cheap q.val
    have pm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    apply le_of_mul_le_mul_left _ pm
    simpa [first,last,p,Walk.cost] using hav
  obtain ⟨q,hq⟩ := line m (le_refl m)
  have sg := pres _ sh ⟨q,q.simple (dag hm)⟩
  change p.cost unitChain ≤ q.cost unitChain at sg
  rw [hq] at sg
  have ne : m ≠ 1 := by omega
  simp [p,Walk.cost,unitChain,first,last,ne] at sg
  exact not_le_of_gt zero_lt_one sg

/-- Explicit n = m+1 family. Aspect is strictly greater than n−1. -/
theorem matching (m : ℕ) (hm : 2 ≤ m) :
    Fintype.card (Vertex m) = m+1 ∧ Acyclic (@Arc m) ∧ Positive (@Arc m) unitChain ∧
      ∀ h : Weight (Vertex m), Positive Arc h → Preserves Arc unitChain h →
        ∃ r, Aspect Arc h r ∧ (m : ℝ) < r := by
  refine ⟨Fintype.card_fin _,dag hm,positive,?_⟩
  intro h pos pres
  obtain ⟨r,ar⟩ := aspect_exists ⟨first m,last m,Or.inr ⟨rfl,rfl⟩⟩ pos
  exact ⟨r,ar,figure2 hm pres ar⟩
end BBW.Chain
