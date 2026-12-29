import Unlayered.MoveCosts
import Unlayered.Decomposition
namespace Unlayered.Product.Config
open Grid SimpleGraph Finset
noncomputable section
variable (C : Config) (a : C.Demand)

def Covered (L : C.Record) := ∀ e ∈ L, (∀ x ∈ e, C.Core x) ∨ e ∈ C.route a
def Here (u : C.Node) (j : ℕ) := j ≤ len C.ho a ∧ C.Located (C.loc a j) u

namespace MoveCosts
variable {C a} {gap : ℕ} (M : C.MoveCosts a gap)
  {u v w : C.Node} {A B : C.Record} {k l : ℕ}

def D : C.Node → ℝ
  | .inl (o,_) => M.sep.D o
  | .inr _ => 0

def Φ : C.Node → ℝ
  | .inl (_,s) => M.φ s
  | .inr _ => 0

def delta (u v : C.Node) (L : C.Record) := (L.length : ℝ) - (M.D v - M.D u)
def debit (u v : C.Node) (L : C.Record) := M.delta u v L - (M.Φ v - M.Φ u)

structure Good (u v : C.Node) (L : C.Record) (k : ℕ) : Prop where
  progress : M.D v - M.D u ≤ k*C.fee a
  actual : k*C.fee a + (M.Φ v - M.Φ u) ≤ L.length
  aligned : M.D v - M.D u = k*C.fee a → ∀ j, C.Here a u j →
    C.Here a v (j+k) ∧ C.Covered a L

theorem nonnegative (h : M.Good u v A k) : 0 ≤ M.debit u v A := by
  unfold debit delta
  linarith only [h.actual,h.progress]

theorem append (h : M.Good u v A k) (h' : M.Good v w B l) : M.Good u w (A++B) (k+l) := by
  have he : ((k+l : ℕ) : ℝ)*C.fee a = k*C.fee a + l*C.fee a := by rw [Nat.cast_add,add_mul]
  constructor
  · linarith only [he,h.progress,h'.progress]
  · rw [List.length_append,Nat.cast_add,Nat.cast_add]
    linarith only [he,h.actual,h'.actual]
  · intro h₁ j hj
    obtain ⟨hi,ha⟩ := h.aligned (by linarith only [h₁,he,h.progress,h'.progress]) j hj
    obtain ⟨ht,hb⟩ := h'.aligned (by linarith only [h₁,he,h.progress,h'.progress]) _ hi
    rw [← Nat.add_assoc]
    exact ⟨ht,fun e hh => (List.mem_append.mp hh).elim (ha e) (hb e)⟩

theorem add_debit (u v w : C.Node) (A B : C.Record) :
    M.debit u w (A++B) = M.debit u v A + M.debit v w B := by
  unfold debit delta
  rw [List.length_append,Nat.cast_add]
  ring

theorem start : M.D (C.pair a).1 = 0 := M.sep.prices.start

theorem finish : M.D (C.pair a).2 = (C.reference a : ℝ) := by
  rw [show M.D (C.pair a).2 = len C.ho a * C.fee a from M.sep.total]
  simp [reference,fee]

theorem total (p : C.product.Walk (C.pair a).1 (C.pair a).2) :
    M.debit (C.pair a).1 (C.pair a).2 p.edges = (p.length : ℝ) - C.reference a := by
  unfold debit delta
  rw [M.start,M.finish,Walk.length_edges,show M.Φ (C.pair a).1 = M.Φ (C.pair a).2 by rfl]
  ring

theorem extra (p : C.product.Walk (C.pair a).1 (C.pair a).2)
    (h : M.Good (C.pair a).1 (C.pair a).2 p.edges k) (hd : ¬ C.Covered a p.edges) :
    C.reference a + (C.m+1) ≤ p.length := by
  have hs := h.progress
  rw [M.start,sub_zero,show M.D (C.pair a).2 = len C.ho a * C.fee a from M.sep.total] at hs
  have hne : len C.ho a ≠ k := by
    intro he
    exact hd (h.aligned (by rw [M.start,sub_zero,← he]; exact M.sep.total)
      0 ⟨Nat.zero_le _,C.in_copy ..⟩).2
  have hf : 0 < C.fee a := by unfold fee;positivity
  have hlt : len C.ho a < k := lt_of_le_of_ne (by exact_mod_cast le_of_mul_le_mul_right hs hf) hne
  have hh := h.actual
  rw [show M.Φ (C.pair a).1 = M.Φ (C.pair a).2 by rfl,sub_self,add_zero,Walk.length_edges] at hh
  unfold fee at hh
  have hu : k*(len C.hi (C.label a)+(C.m+1)) ≤ p.length := by exact_mod_cast hh
  have hv := (Nat.mul_le_mul_right _ hlt).trans hu
  rw [Nat.succ_mul] at hv
  unfold reference
  omega

end MoveCosts
end
end Unlayered.Product.Config
