import Amplification.Counting
open SimpleGraph Finset
namespace Amplification

/-- A layering, with its k coordinates and the position of each active layer. -/
structure Layout (W V : Type*) (k : ℕ) where
  level : W → ℕ
  x : W → Fin k → V

namespace Layout
variable {W V : Type*} {k : ℕ} (D : Layout W V k)
  {a b c s t : W} {H : SimpleGraph W}

/-- Layer edges may only change their own coordinate. Transition edges preserve all. -/
def Step (R : Fin k → SimpleGraph V) (a b : W) : Prop :=
  (D.x a = D.x b ∧ D.level b ≤ D.level a + 1 ∧ D.level a ≤ D.level b + 1) ∨
  ∃ i : Fin k, D.level a = i.val*k ∧ D.level b = i.val*k ∧
    (∀ j, j ≠ i → D.x a j = D.x b j) ∧ (R i).Adj (D.x a i) (D.x b i)

def Within (s t : W) (N : ℕ) (a b : W) : Prop :=
  ∃ (p : H.Walk s a) (q : H.Walk b t), p.length + 1 + q.length ≤ N

/-- A projected walk certificate including the cost of visiting an extremal layer.
The two last inequalities force a toll for changes above or below both endpoints. -/
def Trace (R : Fin k → SimpleGraph V) (a b : W) (n : ℕ) : Prop :=
  ∃ f : Fin k → ℕ, (∀ i, ∃ w : (R i).Walk (D.x a i) (D.x b i), w.length = f i) ∧
    D.level b + ∑ i, f i ≤ D.level a + n ∧
    D.level a + ∑ i, f i ≤ D.level b + n ∧
    ∀ i : Fin k, D.x a i ≠ D.x b i →
      2*(i.val*k) + ∑ j, f j ≤ D.level a + D.level b + n ∧
      D.level a + D.level b + ∑ j, f j ≤ 2*(i.val*k) + n

variable {D} {R : Fin k → SimpleGraph V}

lemma single (h : D.Step R a b) : D.Trace R a b 1 := by
  rcases h with ⟨hx,ha,hb⟩|⟨i,ha,hb,hx,e⟩
  · refine ⟨fun _ => 0, ?_, by simpa, by simpa, by simp [hx]⟩
    intro i
    rw [hx]
    exact ⟨.nil,rfl⟩
  · let f := fun j => if j = i then 1 else 0
    have hf : (∑ j, f j) = 1 := by simp [f]
    refine ⟨f, ?_, by omega, by omega, ?_⟩
    · intro j
      by_cases he : j = i
      · subst j
        exact ⟨e.toWalk, by simp [f]⟩
      · rw [hx j he]
        exact ⟨.nil, by simp [f,he]⟩
    · intro j ne
      have hj : j = i := by by_contra h'; exact ne (hx j h')
      subst j
      omega

lemma compose {m n : ℕ} (h : D.Trace R a b m) (g : D.Trace R b c n) :
    D.Trace R a c (m+n) := by
  obtain ⟨f,hf,h₁,h₂,h₃⟩ := h
  obtain ⟨g,hg,g₁,g₂,g₃⟩ := g
  refine ⟨fun i => f i + g i,?_,by rw [sum_add_distrib]; omega,
    by rw [sum_add_distrib]; omega,?_⟩
  · intro i
    obtain ⟨p,hp⟩ := hf i
    obtain ⟨q,hq⟩ := hg i
    exact ⟨p.append q,by rw [Walk.length_append, hp, hq]⟩
  intro i ne
  rw [sum_add_distrib]
  by_cases he : D.x a i = D.x b i
  · have := g₃ i (he ▸ ne)
    omega
  · have := h₃ i he
    omega

lemma traceWithin {N : ℕ}
    (h : ∀ a b, H.Adj a b → Within (H := H) s t N a b → D.Step R a b)
    (w : H.Walk a t) (p : H.Walk s a) (hN : p.length + w.length ≤ N) :
    D.Trace R a t w.length := by
  induction w with
  | nil =>
    exact ⟨fun _ => 0,fun _ => ⟨.nil,rfl⟩,by simp,by simp,by simp⟩
  | cons e w ih =>
    rw [Walk.length_cons] at hN ⊢
    rw [add_comm]
    exact compose (single (h _ _ e ⟨p,w,by omega⟩))
      (ih h (p.append e.toWalk) (by simp; omega))

lemma trace (h : ∀ a b, H.Adj a b → D.Step R a b)
    (w : H.Walk a b) : D.Trace R a b w.length :=
  traceWithin (s := a) (N := w.length) (fun a b e _ => h a b e) w .nil (by simp)

def Fiber (D : Layout W V k) (s t : W) (i : Fin k) (a : W) : Prop :=
  D.level a = i.val*k ∧ (∀ j, j < i → D.x a j = D.x t j) ∧
    ∀ j, i < j → D.x a j = D.x s j

/-- Any short walk stays in the correct copy whenever it uses a layer edge. -/
theorem forced_fiber (h : ∀ a b, H.Adj a b → D.Step R a b)
    (i : Fin k) (ha : D.level a = i.val*k) (hb : D.level b = i.val*k)
    (hx : ∀ j, j ≠ i → D.x a j = D.x b j) (e : (R i).Adj (D.x a i) (D.x b i))
    {N : ℕ} (hN : D.level s + N < D.level t +
      (∑ j, (R j).dist (D.x s j) (D.x t j)) + 2*k)
    (hw : Within (H := H) s t N a b) :
    D.Fiber s t i a ∧ D.Fiber s t i b := by
  obtain ⟨p,q,hpq⟩ := hw
  obtain ⟨f,hf,h₁,_,h₃⟩ := trace h p
  obtain ⟨g,hg,g₁,_,g₃⟩ := trace h q
  have he : D.Step R a b := .inr ⟨i,ha,hb,hx,e⟩
  have cost : (∑ j, (R j).dist (D.x s j) (D.x t j)) ≤
      (∑ j, f j) + 1 + ∑ j, g j := by
    obtain ⟨l,hl,hl',_,_⟩ := single he
    have bl : (∑ j, l j) ≤ 1 := by omega
    refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_left bl (∑ j, f j)) (∑ j, g j))
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    obtain ⟨u,hu⟩ := hf j
    obtain ⟨v,hv⟩ := hl j
    obtain ⟨w,hw⟩ := hg j
    simpa only [Walk.length_append,hu,hv,hw] using dist_le ((u.append v).append w)
  have left (j : Fin k) (hj : j < i) : D.x b j = D.x t j := by
    by_contra ne
    have hext := (g₃ j ne).2
    have hmul := Nat.mul_le_mul_right k (show j.val+1 ≤ i.val from hj)
    rw [Nat.add_mul, one_mul] at hmul
    omega
  have right (j : Fin k) (hj : i < j) : D.x a j = D.x s j := by
    by_contra ne
    have hext := (h₃ j (Ne.symm ne)).1
    have hmul := Nat.mul_le_mul_right k (show i.val+1 ≤ j.val from hj)
    rw [Nat.add_mul, one_mul] at hmul
    omega
  exact ⟨⟨ha,fun j hj => (hx j hj.ne).trans (left j hj),right⟩,
    ⟨hb,left,fun j hj => (hx j hj.ne').symm.trans (right j hj)⟩⟩
end Layout
end Amplification
