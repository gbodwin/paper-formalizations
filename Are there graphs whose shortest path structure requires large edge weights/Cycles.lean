import Weights
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/- Common comparison argument for the directed triangle and undirected pentagon. -/
noncomputable section
set_option autoImplicit false
namespace BBW.Cycles

abbrev Level (N : ℕ) := Fin (N+1)
abbrev Node (N k : ℕ) := Level N × Fin k

structure Pattern (k : ℕ) where
  r : Equiv.Perm (Fin k)
  c : Equiv.Perm (Fin k)
  shift : ∀ a, c (r a) = r (r (c a))
  move : ∀ a, a ≠ r a
  move2 : ∀ a, a ≠ r (r a)

variable {N k : ℕ} (S : Pattern k)
def Next (i j : Level N) : Prop := j.val = i.val+1

def Forward (x y : Node N k) : Prop :=
  (x.1 = y.1 ∧ S.r x.2 = y.2) ∨ (Next x.1 y.1 ∧ S.c x.2 = y.2)

def Edge (und : Prop) (x y : Node N k) : Prop :=
  Forward S x y ∨ (und ∧ Forward S y x)

variable {S} {und : Prop} {i j : Level N}
theorem horiz (s : Level N) (a : Fin k) :
    Edge S und (s,a) (s,S.r a) := Or.inl (Or.inl ⟨rfl,rfl⟩)

theorem cross (hij : Next i j) (a : Fin k) :
    Edge S und (i,a) (j,S.c a) := Or.inl (Or.inr ⟨hij,rfl⟩)

variable (S und) in
def blue (hij : Next i j) (a : Fin k) :
    Path (Edge S und) (i,a) (j,S.r (S.r (S.c a))) := by
  refine ⟨.cons (cross hij a) (.cons (horiz j _) (.cons (horiz j _) (.nil _))), ?_⟩
  have ne : i ≠ j := by intro eq; subst j; unfold Next at hij; omega
  simp [Walk.nodes,ne,S.move,S.move2]

variable (S und) in
def red (hij : Next i j) (a : Fin k) :
    Path (Edge S und) (i,a) (j,S.r (S.r (S.c a))) := by
  have e : Edge S und (i,S.r a) (j,S.r (S.r (S.c a))) := by
    rw [← S.shift]; exact cross hij _
  refine ⟨.cons (horiz i _) (.cons e (.nil _)), ?_⟩
  have ne : i ≠ j := by intro eq; subst j; unfold Next at hij; omega
  simp [Walk.nodes,ne,S.move]

variable (S) in
def total (w : Weight (Node N k)) (i : Level N) : ℝ :=
  ∑ a : Fin k, w (i,a) (i,S.r a)

/-- With the literal hypotheses of Lemmas 2.2 and 3.2, ties are possible. -/
theorem doubles {w : Weight (Node N k)} (hij : Next i j)
    (keep : ∀ a, Shortest w (blue S und hij a)) :
    2 * total S w j ≤ total S w i := by
  let X (a : Fin k) := w (i,a) (j,S.c a)
  let A (a : Fin k) := w (i,a) (i,S.r a)
  let B (a : Fin k) := w (j,a) (j,S.r a)
  have point (a : Fin k) :
      X a + (B (S.c a) + B (S.r (S.c a))) ≤ A a + X (S.r a) := by
    have h := keep a (red S und hij a)
    simpa only [blue,red,Walk.cost,add_zero,X,A,B,S.shift] using h
  have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => point a)
  simp only [Finset.sum_add_distrib] at h
  have perm : (∑ a, B (S.r (S.c a))) = ∑ a, B a :=
    Equiv.sum_comp (S.c.trans S.r) B
  rw [Equiv.sum_comp S.c B,perm,Equiv.sum_comp S.r X] at h
  change 2 * (∑ a, B a) ≤ ∑ a, A a
  linarith

theorem multiply (f : Level N → ℝ)
    (step : ∀ i j, Next i j → 2 * f j ≤ f i) :
    2^N * f (Fin.last N) ≤ f 0 := by
  have aux (l : ℕ) (hl : l ≤ N) : 2^l * f ⟨l,by omega⟩ ≤ f 0 := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ,mul_assoc]
      exact (mul_le_mul_of_nonneg_left (step ⟨l,by omega⟩ ⟨l+1,by omega⟩ rfl)
        (by positivity)).trans (ih (by omega))
  exact aux N (le_refl N)

variable (S und) in
def Keeps (w : Weight (Node N k)) : Prop :=
  ∀ ⦃u v : Level N⦄ (h : Next u v) (a : Fin k), Shortest w (blue S und h a)

/-- Lemmas 2.2 and 3.2 in a common finite form. No symmetry of H is needed. -/
theorem forced (hk : 0 < k) {w : Weight (Node N k)}
    (keep : Keeps S und w) {r : ℝ} (ar : Aspect (Edge S und) w r) :
    (2 : ℝ)^N ≤ r := by
  obtain ⟨pos,m,M,lo,hi,rfl⟩ := ar
  have bounds (t : Level N) : (k:ℝ)*m ≤ total S w t ∧ total S w t ≤ (k:ℝ)*M := by
    have lower := Finset.sum_le_sum (s := Finset.univ)
      (fun a _ => lo.2 (horiz (S := S) t a))
    have upper := Finset.sum_le_sum (s := Finset.univ)
      (fun a _ => hi.2 (horiz (S := S) t a))
    constructor
    · simpa [total] using lower
    · simpa [total] using upper
  have recu := multiply (total S w) (fun _ _ h => doubles h (keep h))
  have b := (mul_le_mul_of_nonneg_left (bounds (Fin.last N)).1
    (show (0:ℝ) ≤ 2^N by positivity)).trans (recu.trans (bounds 0).2)
  obtain ⟨x,y,e,rfl⟩ := lo.1
  apply (le_div_iff₀ (pos e)).mpr
  apply le_of_mul_le_mul_left _ (show (0:ℝ)< k by exact_mod_cast hk)
  linarith


/-- Odd rows of triangles are reflected so that all internal arcs run forward.
With zero-based indexing, doubling modulo three implements reflection. -/
def tri : Pattern 3 where
  r := ⟨fun a => ⟨(a.val+1)%3,by omega⟩,fun a => ⟨(a.val+2)%3,by omega⟩,
        by decide,by decide⟩
  c := ⟨fun a => ⟨(2*a.val)%3,by omega⟩,fun a => ⟨(2*a.val)%3,by omega⟩,
        by decide,by decide⟩
  shift := by decide
  move := by decide
  move2 := by decide

def pent : Pattern 5 where
  r := ⟨fun a => ⟨(a.val+1)%5,by omega⟩,fun a => ⟨(a.val+4)%5,by omega⟩,
        by decide,by decide⟩
  c := ⟨fun a => ⟨(2*a.val)%5,by omega⟩,fun a => ⟨(3*a.val)%5,by omega⟩,
        by decide,by decide⟩
  shift := by decide
  move := by decide
  move2 := by decide

theorem lemma22 {w : Weight (Node N 3)} (keep : Keeps tri False w)
    {r : ℝ} (ar : Aspect (Edge tri False) w r) : (2 : ℝ)^N ≤ r :=
  forced (by decide) keep ar

theorem lemma32 {w : Weight (Node N 5)} (keep : Keeps pent True w)
    {r : ℝ} (ar : Aspect (Edge pent True) w r) : (2 : ℝ)^N ≤ r :=
  forced (by decide) keep ar

end BBW.Cycles
